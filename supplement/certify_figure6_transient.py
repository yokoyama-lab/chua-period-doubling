#!/usr/bin/env python3
"""Validate a proposed Figure 6 event prefix starting at the exact initial state."""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from time import monotonic

import dyadic


def init_precision(bits):
    # Configure arithmetic before importing the proof helpers that use this scale.
    dyadic.SCALE = 1 << bits
    dyadic.ONE = dyadic.point(1)


def small_exponential(matrix, time, degree):
    """Use the actual norm in the Taylor tail for a small time correction."""
    from dyadic import Interval, SCALE, ceildiv, identity, inf_norm, matmul, matrix_exp

    argument = [[entry*time for entry in row] for row in matrix]
    norm = inf_norm(argument)
    if norm > SCALE//2:
        return matrix_exp(matrix, time, degree)
    term = identity(len(matrix))
    total = term
    bound = SCALE
    for i in range(1, degree+1):
        bound = ceildiv(bound*norm, SCALE*i)
        if bound <= 1:
            tail = 2*bound
            break
        term = [[entry.div_nat(i) for entry in row] for row in matmul(term, argument)]
        total = [[x+y for x,y in zip(a,b,strict=True)] for a,b in zip(total,term,strict=True)]
    else:
        tail = 2*ceildiv(bound*norm, SCALE*(degree+1))
    return [[x + Interval(-tail,tail) for x in row] for row in total]


def enclosure(matrix, initial, time, degree, base=None):
    """A reference at the time midpoint and a derivative over the full interval."""
    from dyadic import Interval, matmul, matrix_exp, matvec

    m = (time.lo + time.hi) // 2
    shift = time - Interval(m, m)
    if base is None:
        transition = matrix_exp(matrix, Interval(m, m), degree)
    else:
        origin, prior = base
        increment = small_exponential(matrix, Interval(m-origin,m-origin), degree)
        transition = matmul(increment, prior)
    reference = matvec(transition, initial)
    full = matvec(small_exponential(matrix, shift, 18), reference)
    return m, shift, reference, matvec(matrix, full), transition


def locate_event(matrix, initial, guard, candidate, degree):
    from dyadic import Interval, dot, matrix_exp, point

    origin = point(candidate).lo
    base = origin, matrix_exp(matrix, Interval(origin,origin), degree)
    for width in (Q(1, 2**17), Q(1, 2**12), Q(1, 2**8)):
        a, b = point(candidate - width).lo, point(candidate + width).hi
        if a <= 0:
            continue
        time = Interval(a,b)
        m, _, reference, speed, _ = enclosure(matrix, initial, time, degree, base)
        value, slope = dot(guard, reference), dot(guard, speed)
        if slope.hi >= 0:
            continue
        left = value + Interval(a-m, a-m) * slope
        right = value + Interval(b-m, b-m) * slope
        if left.lo > 0 and right.hi < 0:
            break
    else:
        raise ArithmeticError("strict event bracket was not proved")
    for _ in range(12):
        if time.lo == time.hi:
            break
        m, _, reference, speed, _ = enclosure(matrix, initial, time, degree, base)
        value, slope = dot(guard, reference), dot(guard, speed)
        if slope.hi >= 0:
            raise ArithmeticError("the event derivative enclosure includes zero")
        next_time = Interval(m,m) - value * slope.reciprocal()
        new = Interval(max(time.lo, next_time.lo), min(time.hi, next_time.hi))
        if new.lo > new.hi:
            raise ArithmeticError("event enclosure became empty")
        if 4 * (new.hi - new.lo) >= 3 * (time.hi - time.lo):
            time = new
            break
        time = new
    return time, base


def cover_guards(matrix, initial, duration, guards, start, end):
    from dyadic import Interval, SCALE, dot

    count = 0
    todo = [(0, SCALE, 0)]
    while todo:
        a, b, depth = todo.pop()
        _, shift, reference, speed, _ = enclosure(matrix, initial, duration * Interval(a,b), 18)
        verified = True
        for name, guard in guards.items():
            at_start, at_end = a == 0 and name == start, b == SCALE and name == end
            slope = dot(guard, speed)
            if at_start and at_end:
                verified = False
            elif at_start:
                verified = slope.lo > 0
            elif at_end:
                verified = slope.hi < 0
            else:
                verified = (dot(guard, reference) + shift * slope).lo > 0
            if not verified:
                break
        if verified:
            count += 1
        elif depth >= 18:
            raise ArithmeticError(f"guard sign not proved for {name}")
        else:
            m = (a+b)//2
            todo.extend(((a,m,depth+1), (m,b,depth+1)))
    return count


def next_mode(diode, active, event):
    if event == "filter":
        return diode, not active
    if event == "section":
        return diode, active
    exterior = -1 if event == "left" else 1
    if diode not in (0, exterior):
        raise ArithmeticError(f"event {event} cannot exit diode mode {diode}")
    return (exterior if diode == 0 else 0), active


def projected_endpoint(transition, states, guard, speed, start):
    """Keep the shared initial displacement in the event-time correction."""
    from certify_orbit import BOUNDARY, DEFAULT_GAIN
    from dyadic import Interval, ZERO, dot, matvec, point

    center = [Interval((x.lo+x.hi)//2, (x.lo+x.hi)//2) for x in states]
    slope = point(DEFAULT_GAIN * Q(7,100))
    if start == "filter":
        center[1] = slope * (center[2] - point(BOUNDARY))
    delta = [x-y for x,y in zip(states, center, strict=True)]
    base = matvec(transition, center)
    residual = dot(guard, base)
    normal = [dot(guard, col) for col in zip(*transition, strict=True)]
    inverse_speed = dot(guard, speed).reciprocal()
    endpoint = []
    for value, velocity, row in zip(base, speed, transition, strict=True):
        ratio = velocity * inverse_speed
        projection = [entry - ratio*component for entry,component in zip(row,normal,strict=True)]
        if start == "filter":
            # The previous switching equation makes delta_y and delta_z dependent.
            projection[2] += slope*projection[1]
            projection[1] = ZERO
        endpoint.append(value - ratio*residual + dot(projection, delta))
    return endpoint


def one_event(initial, diode, active, start, event, estimate, degree):
    from certify_orbit import BOUNDARY, DEFAULT_GAIN, field, guard_rows
    from dyadic import Interval, ONE, point

    following = next_mode(diode, active, event)
    guards = guard_rows(DEFAULT_GAIN)
    sign = {"left": diode != -1, "right": diode == 1, "filter": active}
    physical = {key: [point(x if sign[key] else -x) for x in guards[key]] for key in sign}
    terminal = [point(-x) for x in guards["section"]] if event == "section" else physical[event]
    matrix = [[point(entry) for entry in row] for row in field(diode, active)]
    duration, base = locate_event(matrix, initial, terminal, estimate, degree)
    count = cover_guards(matrix, initial, duration, physical, start, event)
    _, shift, reference, speed, transition = enclosure(matrix, initial, duration, degree, base)
    direct = [value + shift*slope for value, slope in zip(reference, speed, strict=True)]
    projected = projected_endpoint(transition, initial, terminal, speed, start)
    endpoint = [
        Interval(max(a.lo,b.lo), min(a.hi,b.hi)) for a,b in zip(direct, projected, strict=True)
    ]
    if any(x.lo > x.hi for x in endpoint):
        raise ArithmeticError("event endpoint enclosures became disjoint")
    if event in ("left", "right"):
        endpoint[0] = point(-1 if event == "left" else 1)
    elif event == "filter":
        endpoint[1] = point(DEFAULT_GAIN*Q(7,100)) * (endpoint[2]-point(BOUNDARY))
    else:
        endpoint[1] = point(0)
    endpoint[3] = ONE
    return following, duration, endpoint, count


def propose_local_event(states, mode, center, radius):
    import numpy as np
    from scipy.integrate import solve_ivp

    from certify_orbit import DEFAULT_GAIN, field, guard_rows
    from dyadic import SCALE

    initial = np.asarray([(x.lo + x.hi) / (2*SCALE) for x in states[:3]])
    matrix = np.asarray(field(*mode), dtype=float)
    rows = guard_rows(DEFAULT_GAIN)
    diode, active = mode
    signs = {"left": diode != -1, "right": diode == 1, "filter": active}
    if diode == 0 and not active:
        signs["section"] = False
    detectors = []
    for name, sign in signs.items():
        row = np.asarray(rows[name], dtype=float)
        if not sign:
            row = -row

        def guard(time, state, row=row):
            return row[:3] @ state + row[3]

        guard.terminal = name != "section"
        guard.direction = -1
        detectors.append(guard)
    approximation = solve_ivp(
        lambda time, state: matrix[:3,:3] @ state + matrix[:3,3],
        (0, 16), initial, method="DOP853", events=detectors,
        rtol=1e-11, atol=1e-13, max_step=0.08,
    )
    candidates = []
    for name, times, positions in zip(
            signs, approximation.t_events, approximation.y_events, strict=True):
        for time, state in zip(times, positions, strict=True):
            if time <= 0:
                continue
            if name == "section" and max(abs(state[i] - center[i].lo/SCALE) for i in (0,2)) > 4*radius/SCALE:
                continue
            candidates.append((time, name))
    if not candidates:
        raise ArithmeticError("no approximate event within the local time horizon 16")
    time, name = min(candidates)
    return name, format(time, ".17g")


def verify(candidates, trap, max_events, max_time, degree, wall_seconds, adaptive):
    from certify_orbit import decimal_bound
    from dyadic import SCALE, ZERO, ONE, Interval, point

    if SCALE % trap["scale"]:
        raise ValueError("transient precision must cover the trap scale")
    factor = SCALE // trap["scale"]
    center = [Interval(n*factor, n*factor) for n in trap["section_center_scaled"]]
    radius = trap["trap_radius_scale"]*factor
    states = [ONE, ZERO, point(Q(-5,2)), ONE]
    physical_time, start, mode = ZERO, "right", (1,False)
    status, events, diagnostic, counts = "completed_prefix", 0, None, []
    trace = []
    started = monotonic()
    limit = max_events if adaptive else min(max_events, len(candidates["events"]))
    for j in range(limit):
        if monotonic() - started >= wall_seconds:
            status = "timed_out"
            break
        try:
            event, estimate = (
                propose_local_event(states, mode, center, radius)
                if adaptive else candidates["events"][j]
            )
            trace.append([event, estimate])
            next_regime, duration, terminal, count = one_event(
                states, *mode, start, event, Q(estimate), degree,
            )
        except ArithmeticError as error:
            status, diagnostic = "bound_inconclusive", str(error)
            break
        if (physical_time + duration).hi > point(max_time).lo:
            status = "physical_time_limit"
            break
        physical_time += duration
        start, mode, states = event, next_regime, terminal
        counts.append(count)
        events += 1
        if start == "section":
            distance = max((states[axis] - center[axis]).abs_bound() for axis in (0,2))
            if distance < radius:
                status = "entered_trap"
                break
    else:
        if not adaptive and events == len(candidates["events"]):
            status = "completed_candidates"
    return trace, {
        "status": status,
        "diagnostic": diagnostic,
        "physical_time_limit": max_time,
        "event_limit": max_events,
        "wall_seconds_limit": wall_seconds,
        "precision_bits": SCALE.bit_length() - 1,
        "series_degree": degree,
        "candidate_mode": "adaptive" if adaptive else "fixed",
        "candidate_events": len(trace) if adaptive else len(candidates["events"]),
        "verified_events": events,
        "verified_time": [decimal_bound(physical_time.lo, False), decimal_bound(physical_time.hi, True)],
        "endpoint": [[decimal_bound(x.lo, False), decimal_bound(x.hi, True)] for x in states[:3]],
        "endpoint_scaled": [[x.lo, x.hi] for x in states[:3]],
        "last_guard": start,
        "next_mode": list(mode),
        "guard_cover_cells": counts,
        "elapsed_seconds": round(monotonic() - started, 3),
    }


def main():
    base = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-events", type=int, default=12)
    parser.add_argument("--physical-time", type=int, default=2000)
    parser.add_argument("--wall-seconds", type=float, default=45)
    parser.add_argument("--bits", type=int, default=192)
    parser.add_argument("--degree", type=int, default=38)
    parser.add_argument("--adaptive-proposal", action="store_true")
    parser.add_argument("--events-file", type=Path, default=base / "figure6_event_candidates.json")
    parser.add_argument("--save-events", type=Path)
    args = parser.parse_args()
    if not (args.max_events > 0 and 0 < args.physical_time <= 2000
            and args.wall_seconds > 0 and args.bits >= 192 and args.degree > 0):
        parser.error("limits must be positive, physical time at most 2000, precision at least 192 bits")
    init_precision(args.bits)
    data = {} if args.adaptive_proposal else json.loads(args.events_file.read_text())
    trap = json.loads((base / "figure6_trap_certificate.json").read_text())
    trace, result = verify(
        data, trap, args.max_events, args.physical_time, args.degree,
        args.wall_seconds, args.adaptive_proposal,
    )
    if args.save_events is not None:
        args.save_events.write_text(json.dumps({"events": trace}, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

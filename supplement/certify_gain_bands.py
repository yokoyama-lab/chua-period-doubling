#!/usr/bin/env python3
"""Validate two-parameter gain bands of the primary and doubled Chua cycles."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys
import time

import certify_flip as flip
import certify_orbit as orbit
import continuation as taylor
from dyadic import Interval, ONE, SCALE, ZERO, ceildiv, exp_series, identity, point


TARGETS = {"primary": (Q(15), Q("15.28")), "doubled": (Q("15.285"), Q("15.3"))}
COPIES = {"primary": 1, "doubled": 2}
H_WIDTH = Q(1, 2**27)
H0 = orbit.BOUNDARY


def interval(left, right):
    return Interval(point(left).lo, point(right).hi)


def constant(value):
    return taylor.Model(point(value))


def with_error(model, error):
    return taylor.Model(model.a, model.coefficients, model.error + error)


def model_system(state, gain, boundary, segments, direction=None):
    """Enclose residual, sparse Jacobian, H partial, and fixed-time derivatives."""
    size = len(state)
    columns = [[] for _ in state]
    residual, partial, steps, second = [], [], [], []
    for j, (diode, active, event) in enumerate(segments):
        i, k = 4 * j, (4 * j + 4) % size
        matrix = [
            [constant(v) for v in row] for row in orbit.field(diode, active, Q(0))
        ]
        if active:
            matrix[2][2] = -gain
            # Two constant coordinates separate the diode forcing and H forcing.
            # With the last two rows zero, the latter column of exp(tM) is d_H flow.
            lifted = [
                row + [gain if d == 2 else taylor.MZERO] for d, row in enumerate(matrix)
            ]
            lifted.append([taylor.MZERO] * 5)
            exp = taylor.flow(lifted, state[i + 3])
            derivative = [exp[d][4] for d in range(3)]
            transition = [
                row[:3] + [row[3] + h * boundary]
                for row, h in zip(exp[:3], derivative, strict=True)
            ]
            matrix[2][3] = gain * boundary
        else:
            lifted = matrix
            exp = taylor.flow(lifted, state[i + 3])
            transition = exp[:3]
            derivative = [taylor.MZERO] * 3
        guard = [constant(v) for v in orbit.guard_rows(Q(0))[event]]
        if event == "filter":
            guard[2] = -gain
            guard[3] = gain * boundary
        source = state[i : i + 3] + [taylor.MONE]
        target = state[k : k + 3] + [taylor.MONE]
        moved = taylor.matvec(transition, source)
        speed = taylor.matvec(matrix[:3], moved + [taylor.MONE])
        if direction is not None:
            # d_H^2 flow along x(H)=x0+Hs_x, t(H)=t0+Hs_t.
            linear = [row[:3] for row in matrix[:3]]
            initial_slope = taylor.matvec(
                [row[:3] for row in transition], direction[i : i + 3]
            )
            fixed_time_slope = [
                u + v for u, v in zip(initial_slope, derivative, strict=True)
            ]
            acceleration = taylor.matvec(linear, speed)
            slope_rate = taylor.matvec(linear, fixed_time_slope)
            if active:
                slope_rate[2] += gain
            duration_slope = direction[i + 3]
            second.extend(
                (x.scale(point(2)) + duration_slope * y) * duration_slope
                for x, y in zip(slope_rate, acceleration, strict=True)
            )
            # The filter guard's H derivative only uses the constant coordinate.
            second.append(taylor.MZERO)
        steps.append((exp, lifted))
        for d in range(3):
            residual.append(moved[d] - target[d])
            for v in range(3):
                columns[i + v].append((i + d, transition[d][v]))
            columns[k + d] += [(i + d, -taylor.MONE), (i + 3, guard[d])]
            columns[i + 3].append((i + d, speed[d]))
        residual.append(taylor.dot(guard, target))
        partial.extend(derivative)
        partial.append(gain if event == "filter" else taylor.MZERO)
    return residual, columns, partial, steps, second


def premultiplied_bounds(inverse, values):
    entries = list(enumerate(values))
    return [taylor.left_multiply(row, entries).hull().abs_bound() for row in inverse]


def nominal_endpoint(center, gain, segments, inverse, radii, contraction, index):
    value, _, _, _, _ = model_system(
        list(map(constant, center)), constant(gain), constant(H0), segments
    )
    defect = premultiplied_bounds(inverse, value)
    normalized = max(ceildiv(d * SCALE, r) for d, r in zip(defect, radii, strict=True))
    factor = ceildiv(normalized * SCALE, SCALE - contraction)
    return {
        "node": index,
        "radii": radii,
        "root_radii": [ceildiv(r * factor, SCALE) for r in radii],
    }


@dataclass(frozen=True)
class BoundaryJet:
    """Value + coefficient*u + interval remainder, for the common u in [-1,1]."""

    nominal: taylor.Model
    coefficient: taylor.Model = taylor.MZERO
    remainder: Interval = ZERO

    def __add__(self, other):
        return BoundaryJet(
            self.nominal + other.nominal,
            self.coefficient + other.coefficient,
            self.remainder + other.remainder,
        )

    def scale(self, x):
        return BoundaryJet(
            self.nominal.scale(x), self.coefficient.scale(x), self.remainder * x
        )

    def polynomial(self):
        return self.nominal.hull() + self.coefficient.hull() * taylor.UNIT

    def hull(self):
        return self.polynomial() + self.remainder

    def __mul__(self, other):
        error = (self.coefficient * other.coefficient).hull() * taylor.SQUARE
        if self.remainder != ZERO:
            error += self.remainder * other.hull()
        if other.remainder != ZERO:
            error += self.polynomial() * other.remainder
        return BoundaryJet(
            self.nominal * other.nominal,
            self.nominal * other.coefficient + self.coefficient * other.nominal,
            error,
        )


JZERO = BoundaryJet(taylor.MZERO)
JONE = BoundaryJet(taylor.MONE)


def jet_dot(row, column):
    return sum((a * b for a, b in zip(row, column, strict=True)), JZERO)


def flow_jet(exp, generator, coefficient, radius):
    derivative = taylor.matmul(exp, generator)
    time_radius = Interval(-radius, radius)
    shift = coefficient.hull() * taylor.UNIT + time_radius
    norm = max(sum(x.hull().abs_bound() for x in row) for row in generator)
    rho = ceildiv(norm * shift.abs_bound(), SCALE)
    if rho > SCALE // 2:
        raise ArithmeticError("linear boundary expansion exceeds its tail domain")
    # At ||M*shift|| <= 1/2, the matrix exponential tail has norm <= rho^2.
    jet = []
    for row, rates in zip(exp[:3], derivative[:3], strict=True):
        row_norm = sum(x.hull().abs_bound() for x in row)
        tail = ceildiv(row_norm * rho * rho, SCALE * SCALE)
        jet.append(
            [
                BoundaryJet(
                    entry,
                    rate * coefficient,
                    rate.hull() * time_radius + Interval(-tail, tail),
                )
                for entry, rate in zip(row, rates, strict=True)
            ]
        )
    return jet


def boundary_jacobian(steps, predicted, direction, radii, gain, segments):
    columns = [[] for _ in predicted]
    flows = []
    width = point(H_WIDTH)
    boundary = BoundaryJet(constant(H0), constant(H_WIDTH))
    state = [
        BoundaryJet(x, s.scale(width), Interval(-r, r))
        for x, s, r in zip(predicted, direction, radii, strict=True)
    ]
    for j, ((exp, generator), (_, active, event)) in enumerate(
        zip(steps, segments, strict=True)
    ):
        i, k = 4 * j, (4 * j + 4) % len(state)
        transition = flow_jet(exp, generator, state[i + 3].coefficient, radii[i + 3])
        source = state[i : i + 3] + [JONE] + ([boundary] if active else [])
        moved = [jet_dot(row, source) for row in transition]
        target = moved + [JONE] + ([boundary] if active else [])
        speed = [jet_dot(list(map(BoundaryJet, row)), target) for row in generator[:3]]
        guard = [constant(x) for x in orbit.guard_rows(Q(0))[event][:3]]
        if event == "filter":
            guard[2] = -gain
        for d in range(3):
            for v in range(3):
                columns[i + v].append((i + d, transition[d][v]))
            columns[k + d] += [
                (i + d, JONE.scale(-ONE)),
                (i + 3, BoundaryJet(guard[d])),
            ]
            columns[i + 3].append((i + d, speed[d]))
        flows.append([row[:3] for row in transition])
    return columns, flows


def growth_bounds(inverse, columns, radii):
    return [
        sum(
            r
            * sum(
                (entry.scale(-row[k]) for k, entry in col if row[k] != ZERO),
                JONE if i == j else JZERO,
            )
            .hull()
            .abs_bound()
            for j, (r, col) in enumerate(zip(radii, columns, strict=True))
        )
        for i, row in enumerate(inverse)
    ]


def jet_matmul(a, b):
    cols = list(zip(*b, strict=True))
    return [[jet_dot(row, col) for col in cols] for row in a]


def divergence_bound(predicted, radii, gain, segments):
    divergence = taylor.MZERO
    for j, (diode, active, _) in enumerate(segments):
        a = Q(9, 7) if diode == 0 else -Q(18, 7)
        rate = constant(a - 1) - (gain if active else taylor.MZERO)
        duration = with_error(
            predicted[4 * j + 3], Interval(-radii[4 * j + 3], radii[4 * j + 3])
        )
        divergence += rate * duration
    return divergence.hull()


def jury(flows, divergence):
    product = [[BoundaryJet(taylor.Model(x)) for x in row] for row in identity(3)]
    for jet in flows:
        product = jet_matmul(jet, product)
    # The velocity direction has eigenvalue 1, so tr(DP) = tr(product)-1.
    trace = sum((product[i][i] for i in range(3)), JZERO).hull() - ONE
    determinant = exp_series([[divergence]])[0][0]
    return [ONE + trace + determinant, ONE - trace + determinant, ONE - determinant]


def antiperiodic_bound(columns):
    # Last matching equation: replace -d(q_0) by +d(q_0).
    # The terminal section equation d(y_0)=0 is invariant under sign change.
    changed = [list(col) for col in columns]
    for d in range(3):
        changed[d].append((len(columns) - 4 + d, JONE.scale(point(2))))
    inverse = taylor.inverse_candidate(
        [[(i, entry.nominal) for i, entry in col] for col in changed]
    )
    weights = [SCALE] * len(columns)
    for _ in range(5):
        growth = growth_bounds(inverse, changed, weights)
        bound = max(ceildiv(g, w) for g, w in zip(growth, weights, strict=True))
        if bound < SCALE:
            return bound
        weights = [SCALE + ceildiv(g, SCALE) for g in growth]
    raise ArithmeticError(
        f"antiperiodic shooting invertibility not proved: {bound / SCALE:.3g}"
    )


def validate(branch, left, right, samples, slopes, index):
    copies = COPIES[branch]
    segments = orbit.SEGMENTS * copies
    middle = (left + right) / 2
    gain = taylor.Model(point(middle), (point((right - left) / 2),) + taylor.ZEROS[1:])
    gain_hull = interval(left, right)
    h = interval(-H_WIDTH, H_WIDTH)
    boundary = interval(H0 - H_WIDTH, H0 + H_WIDTH)
    prediction = taylor.from_samples(*samples)
    direction = taylor.from_samples(*slopes)
    values, columns, partial, steps, _ = model_system(
        prediction, gain, constant(H0), segments
    )
    inverse = taylor.inverse_candidate(columns)
    nominal = premultiplied_bounds(inverse, values)
    for d, col in zip(direction, columns, strict=True):
        for i, entry in col:
            partial[i] += entry * d
    first = premultiplied_bounds(inverse, partial)
    predicted = [
        with_error(x, h * d.hull()) for x, d in zip(prediction, direction, strict=True)
    ]
    _, _, _, _, second = model_system(
        predicted, gain, taylor.Model(boundary), segments, direction
    )
    curvature = premultiplied_bounds(inverse, second)
    defect = [
        a + ceildiv(h.hi * b, SCALE) + ceildiv(h.hi * h.hi * c, 2 * SCALE * SCALE)
        for a, b, c in zip(nominal, first, curvature, strict=True)
    ]
    radii = [max(2 * d, SCALE // 2**44) for d in defect]
    for _ in range(6):
        columns, flows = boundary_jacobian(
            steps, prediction, direction, radii, gain, segments
        )
        growth = growth_bounds(inverse, columns, radii)
        if all(
            d * SCALE + g < r * SCALE
            for d, g, r in zip(defect, growth, radii, strict=True)
        ):
            break
        radii = [
            max(r, 1 + ceildiv(105 * (d * SCALE + g), 100 * SCALE))
            for r, d, g in zip(radii, defect, growth, strict=True)
        ]
    else:
        raise ArithmeticError(
            f"shooting contraction not proved, max radius {max(radii) / SCALE:.3g}"
        )
    contraction = max(ceildiv(g, r) for g, r in zip(growth, radii, strict=True))
    divergence = divergence_bound(predicted, radii, gain, segments)
    if copies == 1:
        bounds = jury(flows, divergence)
        if any(x.lo <= 0 for x in bounds):
            raise ArithmeticError(
                f"Jury inequalities not proved: {[flip.bounds(x) for x in bounds]}, "
                f"max radius {max(radii) / SCALE:.3g}"
            )
        stability = {"jury_lower": [orbit.decimal_bound(x.lo, False) for x in bounds]}
    else:
        if divergence.hi >= 0:
            raise ArithmeticError("negative integral of divergence not proved")
        anti = antiperiodic_bound(columns)
        stability = {
            "antiperiodic_error_upper": orbit.upper(anti),
            "divergence_upper": orbit.upper(divergence.hi),
        }
    hull = [x.hull() + Interval(-r, r) for x, r in zip(predicted, radii, strict=True)]
    matrices, _, surfaces = flip.dynamics(gain_hull, boundary=boundary)
    guard_cells, _ = orbit.check_guard_enclosures(
        hull,
        matrices * copies,
        {k: row for k, (row, _) in surfaces.items()},
        segments,
        degree=20,
        filter_concavity=True,
    )
    if orbit.check_itinerary(segments) != copies:
        raise ArithmeticError("filter activation count changed")
    margin = min((hull[i + 2] - boundary).lo for i in range(0, len(hull), flip.N))
    if margin <= 0:
        raise ArithmeticError("section safety margin not proved")
    if copies == 2:
        entries = [4 * j for j, (_, active, _) in enumerate(segments) if active]
        if all(
            (hull[entries[0] + i] - hull[entries[1] + i]).lo
            <= 0
            <= (hull[entries[0] + i] - hull[entries[1] + i]).hi
            for i in range(3)
        ):
            raise ArithmeticError("distinct filter entries not proved")
    ends = [
        nominal_endpoint(center, value, segments, inverse, radii, contraction, node)
        for center, value, node in (
            (samples[0], left, index),
            (samples[-1], right, index + 1),
        )
    ]
    if any(
        any(e > r for e, r in zip(end["root_radii"], radii, strict=True))
        for end in ends
    ):
        raise ArithmeticError("nominal endpoint box not proved")
    return {
        "status": "certified",
        "cell": index,
        "ends": ends,
        "contraction_upper": orbit.upper(contraction),
        "guard_cells": sum(guard_cells),
        **stability,
    }


def proposals(branch, left, right, cells):
    import numpy as np
    from scipy.linalg import expm
    from gain_pilot import shooting_root

    if branch == "primary":
        data = json.loads(orbit.INPUT.read_text())
    else:
        data = json.loads((orbit.OUTPUT / "gain_data.json").read_text())["candidates"][
            2
        ]
    init = np.asarray(data["center"], dtype=float) / float(data["scale"])
    anchor = TARGETS[branch][0 if branch == "primary" else 1]
    order = range(4 * cells + 1) if branch == "primary" else range(4 * cells, -1, -1)
    centers = [None] * (4 * cells + 1)
    slopes = [None] * (4 * cells + 1)
    last = anchor
    segments = orbit.SEGMENTS * COPIES[branch]
    for i in order:
        gain = left + (right - left) * Q(i, 4 * cells)
        steps = ceildiv(abs(gain - last).numerator * 2000, abs(gain - last).denominator)
        for j in range(1, max(1, steps) + 1):
            current = last + (gain - last) * Q(j, max(1, steps))
            init, jac = shooting_root(current, init, segments)
        centers[i] = taylor.quantize(init)
        partial = np.zeros_like(init)
        for j, (diode, active, event) in enumerate(segments):
            if active:
                lifted = np.zeros((5, 5))
                lifted[:4, :4] = np.asarray(
                    orbit.field(diode, active, gain), dtype=float
                )
                lifted[2, 4] = float(gain)
                partial[4 * j : 4 * j + 3] = expm(lifted * init[4 * j + 3])[:3, 4]
            if event == "filter":
                partial[4 * j + 3] = float(gain)
        slopes[i] = taylor.quantize(np.linalg.solve(jac, -partial))
        last = gain
    return {
        "branch": branch,
        "range": [str(left), str(right)],
        "cells": cells,
        "centers": centers,
        "slopes": slopes,
    }


def read_input(path):
    contents = path.read_bytes()
    data = json.loads(contents)
    branch, cells = data["branch"], data["cells"]
    left, right = map(Q, data["range"])
    lower, upper = TARGETS[branch]
    if not lower <= left < right <= upper or cells < 1:
        raise ValueError("invalid target range or sample count")
    width = 4 * len(orbit.SEGMENTS) * COPIES[branch]
    for key in ("centers", "slopes"):
        if len(data[key]) != 4 * cells + 1:
            raise ValueError("invalid sample count")
        if any(
            len(c) != width or any(type(x) is not int for x in c) for c in data[key]
        ):
            raise ValueError("invalid sample coordinates")
    return data, hashlib.sha256(contents).hexdigest()


def verify(path, start, stop, seconds):
    data, digest = read_input(path)
    branch, n = data["branch"], data["cells"]
    left, right = map(Q, data["range"])
    if not 0 <= start < stop <= n:
        raise ValueError("invalid shard range")
    started = time.monotonic()
    records = []
    for i in range(start, stop):
        if time.monotonic() - started >= seconds:
            records.append({"status": "timed_out", "cell": i})
            break
        a, b = (left + (right - left) * Q(k, n) for k in (i, i + 1))
        centers, slopes = (
            [[Q(x, taylor.DATA_SCALE) for x in c] for c in data[key][4 * i : 4 * i + 5]]
            for key in ("centers", "slopes")
        )
        try:
            records.append(validate(branch, a, b, centers, slopes, i))
        except ArithmeticError as exc:
            records.append({"status": "inconclusive", "cell": i, "reason": str(exc)})
    return {
        "input_sha256": digest,
        "branch": branch,
        "slice": [start, stop],
        "records": records,
    }


def anchor_matches(branch, raw, end):
    if branch == "primary":
        reference = json.loads(orbit.INPUT.read_text())
        gain, count, bits = Q(15), 1, 28
    else:
        reference = json.loads((orbit.OUTPUT / "gain_data.json").read_text())[
            "candidates"
        ][2]
        gain, count, bits = Q("15.3"), 2, 40
        from gain_pilot import check_cycle

        if not check_cycle(gain, reference, orbit.SEGMENTS * count, bits)["attracting"]:
            raise ArithmeticError("attracting nominal doubled anchor not proved")
    old_box, _, _, _ = orbit.check_shooting(
        reference, gain, orbit.SEGMENTS * count, radius_bits=bits
    )
    center = [point(Q(x, taylor.DATA_SCALE)) for x in raw]
    new_box = [
        x + Interval(-r, r) for x, r in zip(center, end["root_radii"], strict=True)
    ]
    new_tube = [x + Interval(-r, r) for x, r in zip(center, end["radii"], strict=True)]
    if all(
        y.lo <= x.lo <= x.hi <= y.hi for x, y in zip(new_box, old_box, strict=True)
    ) or all(
        y.lo <= x.lo <= x.hi <= y.hi for x, y in zip(old_box, new_tube, strict=True)
    ):
        return True
    # Both existing enclosures contain a zero. On their convex hull, a
    # preconditioned derivative strictly within one of I implies injectivity.
    hull = [
        Interval(min(a.lo, b.lo), max(a.hi, b.hi))
        for a, b in zip(old_box, new_box, strict=True)
    ]
    _, jacobian = orbit.enclosure(hull, gain, orbit.SEGMENTS * count)
    inverse = [
        [point(Q(x, reference["scale"])) for x in row]
        for row in reference["preconditioner"]
    ]
    return flip.identity_error(inverse, jacobian) < SCALE


def shared_root(branch, gain, raw, a, b):
    if a["node"] != b["node"]:
        raise ValueError("inconsistent shared endpoint index")
    if all(r <= s for r, s in zip(a["root_radii"], b["radii"], strict=True)) or all(
        r <= s for r, s in zip(b["root_radii"], a["radii"], strict=True)
    ):
        return True
    center = [point(Q(x, taylor.DATA_SCALE)) for x in raw]
    radii = [max(x, y) for x, y in zip(a["root_radii"], b["root_radii"], strict=True)]
    hull = [x + Interval(-r, r) for x, r in zip(center, radii, strict=True)]
    segments = orbit.SEGMENTS * COPIES[branch]
    _, jacobian = orbit.enclosure(hull, gain, segments)
    inverse = taylor.inverse_candidate(
        [
            [(i, taylor.Model(jacobian[i][j])) for i in range(len(center))]
            for j in range(len(center))
        ]
    )
    return flip.identity_error(inverse, jacobian) < SCALE


def assemble(path, reports):
    data, digest = read_input(path)
    branch, n = data["branch"], data["cells"]
    records = {}
    for report in reports:
        result = json.loads(report.read_text())
        if result["input_sha256"] != digest or result["branch"] != branch:
            raise ValueError("report refers to a different input")
        start, stop = result["slice"]
        if not 0 <= start < stop <= n:
            raise ValueError("invalid report range")
        for offset, record in enumerate(result["records"]):
            i = record["cell"]
            if not start <= i == start + offset < stop or i in records:
                raise ValueError("duplicate or out-of-order report")
            if record["status"] not in ("certified", "inconclusive", "timed_out"):
                raise ValueError("unknown verification status")
            records[i] = record
    success = {i: r for i, r in records.items() if r["status"] == "certified"}
    left, right = map(Q, data["range"])
    joined = set()
    unjoined = []
    for i in range(n - 1):
        if i not in success or i + 1 not in success:
            continue
        a, b = success[i]["ends"][1], success[i + 1]["ends"][0]
        node = i + 1
        if a["node"] != node or b["node"] != node:
            raise ValueError("inconsistent shared endpoint index")
        if shared_root(
            branch, left + (right - left) * Q(node, n), data["centers"][4 * node], a, b
        ):
            # Nonsingular Jacobians extend equality at H0 to the whole edge
            # by local uniqueness and continuity of the two solutions.
            joined.add(node)
        else:
            unjoined.append(node)
    gain_limits = left, right
    full_target = gain_limits == TARGETS[branch]
    attached = False
    side = 0 if branch == "primary" else 1
    index = 0 if side == 0 else n - 1
    connected = None
    if gain_limits[side] == TARGETS[branch][side] and index in success:
        attached = anchor_matches(
            branch,
            data["centers"][0 if side == 0 else -1],
            success[index]["ends"][side],
        )
        if attached:
            if side == 0:
                stop = next((i for i in range(1, n) if i not in joined), n)
                connected = [str(left), str(left + (right - left) * Q(stop, n))]
            else:
                start = next((i for i in range(n - 1, 0, -1) if i not in joined), 0)
                connected = [str(left + (right - left) * Q(start, n)), str(right)]
    stability = {}
    if success:
        if branch == "primary":
            stability["jury_lower"] = [
                str(min(Q(r["jury_lower"][j]) for r in success.values()))
                for j in range(3)
            ]
        else:
            for key in ("antiperiodic_error_upper", "divergence_upper"):
                stability[key] = str(max(Q(r[key]) for r in success.values()))
    return {
        "status": ("complete" if full_target else "anchored_partial_range")
        if attached and len(joined) == n - 1
        else "covered_partial_range"
        if len(success) == n and not full_target
        else "incomplete",
        "input_sha256": digest,
        "branch": branch,
        "gain_range": data["range"],
        "boundary_range": [str(H0 - H_WIDTH), str(H0 + H_WIDTH)],
        "certified_cells": len(success),
        "cells": n,
        "joined_edges": len(joined),
        "unjoined_edges": unjoined,
        "nominal_anchor_matches": attached,
        "anchor_connected_range": connected,
        "guard_cells": sum(r["guard_cells"] for r in success.values()),
        "contraction_upper": str(
            max(Q(r["contraction_upper"]) for r in success.values())
        )
        if success
        else None,
        "inconclusive": [r for r in records.values() if r["status"] == "inconclusive"],
        "timed_out": [i for i, r in records.items() if r["status"] == "timed_out"],
        "unreported": [i for i in range(n) if i not in records],
        **stability,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    propose = sub.add_parser("propose")
    propose.add_argument("branch", choices=TARGETS)
    propose.add_argument("--left", type=Q)
    propose.add_argument("--right", type=Q)
    propose.add_argument("--cells", type=int, required=True)
    check = sub.add_parser("verify")
    check.add_argument("input", type=Path)
    check.add_argument("--start", type=int, default=0)
    check.add_argument("--stop", type=int, required=True)
    check.add_argument("--seconds", type=float, default=600)
    join = sub.add_parser("assemble")
    join.add_argument("input", type=Path)
    join.add_argument("reports", type=Path, nargs="+")
    args = parser.parse_args()
    if args.command == "propose":
        lo, hi = TARGETS[args.branch]
        left, right = (
            args.left if args.left is not None else lo,
            args.right if args.right is not None else hi,
        )
        if not lo <= left < right <= hi or args.cells < 1:
            parser.error("invalid target range or sample count")
        output = proposals(args.branch, left, right, args.cells)
        code = 0
    elif args.command == "verify":
        if not 0 < args.seconds < float("inf"):
            parser.error("seconds must be positive and finite")
        output = verify(args.input, args.start, args.stop, args.seconds)
        statuses = {r["status"] for r in output["records"]}
        code = (
            124 if "timed_out" in statuses else 2 if "inconclusive" in statuses else 0
        )
    else:
        output = assemble(args.input, args.reports)
        code = 0 if output["status"] == "complete" else 2
    print(json.dumps(output, separators=(",", ":")))
    return code


if __name__ == "__main__":
    sys.exit(main())

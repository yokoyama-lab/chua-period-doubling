#!/usr/bin/env python3
"""Check a finite, independently replayable partition of the doubled branch.

Every successful slab includes fixed-amplitude root boxes at both exact
endpoints. Exact center and radius equality identify common endpoint roots between workers.
"""

import argparse
import hashlib
import json
import sys
import time
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path

import certify_doubled_branch as dbl
import certify_doubled_extension as ext
import certify_flip as flip
import certify_orbit as orbit
import continuation as cont
from dyadic import ONE, SCALE, ZERO, Interval, ceildiv, matvec, point


@dataclass
class Node:
    amplitude: Q
    center: list
    inverse: list
    box: list
    digest: str
    witness: list


def exact(raw):
    return Interval(raw, raw)


def read_bounds():
    critical = json.loads(
        (orbit.OUTPUT / "doubled_extension_critical.json").read_text()
    )
    upper = json.loads((orbit.OUTPUT / "doubled_extension_upper.json").read_text())
    if critical["dyadic_denominator"] != SCALE or upper["dyadic_denominator"] != SCALE:
        raise ValueError("extension certificates must use the checker scale")
    return (
        critical["amplitude_interval_dyadic_numerators"][1],
        upper["amplitude_interval_dyadic_numerators"][0],
    )


def proposal(amplitude, initial, corrections=3):
    squared = point(amplitude**2)
    values = initial
    # The first two Newton steps update the approximate inverse. The fixed
    # inverse is then sufficient to refine nearby point candidates.
    for _ in range(2):
        residual, jac, _ = dbl.system(values, squared)
        inverse = ext.inverse_candidate(jac)
        values = flip.midpoints(
            flip.add(values, flip.scale(-ONE, matvec(inverse, residual)))
        )
    values = correct(values, inverse, squared, corrections)
    return values, inverse


def correct(values, inverse, squared, corrections):
    for _ in range(corrections):
        residual = [
            x.hull()
            for x in ext.residual_model(
                list(map(cont.Model, values)), cont.Model(squared)
            )
        ]
        values = flip.midpoints(
            flip.add(values, flip.scale(-ONE, matvec(inverse, residual)))
        )
    return values


def certify_node(amplitude, seed):
    values, inverse = proposal(amplitude, seed)
    squared = point(amplitude**2)
    residual, jac, _ = dbl.system(values, squared)
    inverse = ext.inverse_candidate(jac)
    # At a single exact parameter the Jacobian evaluation also provides a
    # tighter point correction than the cheaper model evaluator above.
    for _ in range(3):
        values = flip.midpoints(
            flip.add(values, flip.scale(-ONE, matvec(inverse, residual)))
        )
        residual, _, _ = dbl.system(values, squared)
    defect = max(x.abs_bound() for x in matvec(inverse, residual))
    radius = max(3 * defect, SCALE // 2**58)
    box = [x + Interval(-radius, radius) for x in values]
    _, jac, _ = dbl.system(box, squared)
    contraction = flip.identity_error(inverse, jac)
    if defect * SCALE + contraction * radius >= radius * SCALE:
        raise ArithmeticError(f"endpoint inclusion failed at a={amplitude}")
    token = [str(amplitude), radius, [x.lo for x in values]]
    digest = hashlib.sha256(
        json.dumps(token, separators=(",", ":")).encode()
    ).hexdigest()
    return Node(amplitude, values, inverse, box, digest, token[1:])


def make_seed(lo, hi):
    origin = flip.midpoints(dbl.known_origin())
    a_upper, upper = ext.upper_anchor()
    upper = flip.midpoints(upper)
    p_upper = Q((a_upper.lo + a_upper.hi) // 2, SCALE) ** 2
    # Independent workers start each endpoint from the same four coarse
    # Newton samples. This controls interpolation error for interior nodes.
    coarse = []
    for i in range(5):
        a = lo + (hi - lo) * Q(i, 4)
        factor = point(a**2 / p_upper)
        initial = flip.midpoints(
            flip.add(
                origin, flip.scale(factor, flip.add(upper, flip.scale(-ONE, origin)))
            )
        )
        values, _ = proposal(a, initial, corrections=4)
        coarse.append([Q(x.lo, SCALE) for x in values])
    models = cont.from_samples(*coarse)

    def seed(a):
        u = point((2 * a - lo - hi) / (hi - lo))
        return flip.midpoints([cont.value_at(x, u) for x in models])

    return seed


def inclusion_of_node(node, predicted, u, weights, radius):
    center = [cont.value_at(model, u) for model in predicted]
    return (
        ext.norm([a - b for a, b in zip(node.box, center, strict=True)], weights)
        <= radius
    )


def validate_slab(left, right, seed, parts):
    a, b = left.amplitude, right.amplitude
    amplitude = cont.Model(point((a + b) / 2), (point((b - a) / 2), ZERO, ZERO, ZERO))
    squared = amplitude * amplitude
    midpoint = (a + b) / 2
    mid, inverse = proposal(midpoint, seed(midpoint))
    samples = [[Q(x.lo, SCALE) for x in left.center]]
    for numerator in (1, 2, 3):
        amp = a + (b - a) * Q(numerator, 4)
        center = (
            mid if numerator == 2 else correct(seed(amp), inverse, point(amp**2), 5)
        )
        samples.append([Q(x.lo, SCALE) for x in center])
    samples.append([Q(x.lo, SCALE) for x in right.center])
    predicted = cont.from_samples(*samples)
    hull = [x.hull() for x in predicted]
    _, jac, _ = dbl.system(hull, squared.hull())
    weights = ext.weights_for(ext.identity_error(inverse, jac))
    residual = list(enumerate(ext.residual_model(predicted, squared)))
    defect = ext.norm(
        [cont.left_multiply(row, residual).hull() for row in inverse], weights
    )
    corner = max(
        ext.norm([x - y for x, y in zip(node.box, estimate, strict=True)], weights)
        for node, u in ((left, -ONE), (right, ONE))
        for estimate in ([cont.value_at(x, u) for x in predicted],)
    )
    radius = max(3 * defect, corner, dbl.RADIUS_FLOOR)
    enclosure = ext.expand(hull, radius, weights)
    _, jac, _ = dbl.system(enclosure, squared.hull())
    contraction = ext.matrix_norm(ext.identity_error(inverse, jac), weights)
    if defect * SCALE + contraction * radius >= radius * SCALE:
        raise ArithmeticError(
            f"slab inclusion failed: q={contraction / SCALE:.9g}, defect={defect / SCALE:.9g}, radius={radius / SCALE:.9g}"
        )
    if not (
        inclusion_of_node(left, predicted, -ONE, weights, radius)
        and inclusion_of_node(right, predicted, ONE, weights, radius)
    ):
        raise ArithmeticError("common endpoint enclosure not inside the slab tube")
    model = [
        cont.Model(x.a, x.coefficients, x.error + Interval(-r, r))
        for x, w in zip(predicted, weights, strict=True)
        for r in (ceildiv(radius * w, SCALE),)
    ]
    slopes = []
    for i in range(parts):
        u = Interval(point(Q(2 * i, parts) - 1).lo, point(Q(2 * (i + 1), parts) - 1).hi)
        local = [cont.value_at(x, u) + x.error for x in model]
        p = cont.value_at(squared, u) + squared.error
        _, jac, rhs = dbl.system(local, p)
        k = ext.matrix_norm(ext.identity_error(inverse, jac), weights)
        if k >= SCALE:
            raise ArithmeticError("derivative-subinterval contraction not proved")
        slope = ext.slope_bound(inverse, jac, [-x for x in rhs], weights, k)
        if slope.lo <= 0:
            raise ArithmeticError(
                f"gain derivative not proved on subinterval {i}: {flip.bounds(slope)}"
            )
        slopes.append(slope)
    trace = ext.check_stability(model, amplitude)
    if trace.lo <= -SCALE:
        raise ArithmeticError(f"return trace exclusion failed: {flip.bounds(trace)}")
    phases = ext.physical([x.hull() for x in model], amplitude.hull())
    safety = min((phases[i + 2] - point(orbit.BOUNDARY)).lo for i in (0, dbl.N))
    if safety <= 0:
        raise ArithmeticError("positive section safety margins not proved")
    matrices, _, surfaces = flip.dynamics(enclosure[-1])
    guards = {name: row for name, (row, _) in surfaces.items()}
    covers, _ = orbit.check_guard_enclosures(
        phases,
        matrices * 2,
        guards,
        orbit.SEGMENTS * 2,
        degree=18,
        filter_concavity=True,
    )
    entry = 4 * next(j for j, (_, active, _) in enumerate(orbit.SEGMENTS) if active)
    if all(x.lo <= 0 <= x.hi for x in enclosure[dbl.N + entry : dbl.N + entry + 3]):
        raise ArithmeticError("distinct filter entries not proved")
    divergence = sum(
        (
            sum((m[i][i] for i in range(3)), ZERO) * phases[4 * j + 3]
            for j, m in enumerate(matrices * 2)
        ),
        ZERO,
    )
    if divergence.hi >= 0:
        raise ArithmeticError("negative divergence integral not proved")
    return {
        "weighted_contraction_upper": orbit.upper(contraction),
        "gain_slope_lower": orbit.decimal_bound(min(x.lo for x in slopes), False),
        "trace_lower": orbit.decimal_bound(trace.lo, False),
        "divergence_upper": orbit.upper(divergence.hi),
        "safety_margin_lower": orbit.decimal_bound(safety, False),
        "guard_cover_cells": sum(covers),
    }


def attach(node, side):
    witness = {}
    bits, parts = (14, 1) if side == "critical" else (18, 4)
    ext.verify(side, bits, "quartic", parts, endpoint_witness=witness)
    if Q(witness["amplitude"], SCALE) != node.amplitude:
        raise ArithmeticError("replayed extension has different endpoint amplitude")
    difference = [a - b for a, b in zip(node.box, witness["prediction"], strict=True)]
    if ext.norm(difference, witness["weights"]) > witness["radius"]:
        raise ArithmeticError(
            "common endpoint enclosure does not attach to existing extension"
        )


def emit(value):
    print(json.dumps(value, separators=(",", ":")), flush=True)


def run(args):
    lo_raw, hi_raw = read_bounds()
    lo, hi = Q(lo_raw, SCALE), Q(hi_raw, SCALE)
    start = time.monotonic()
    seed = make_seed(lo, hi)
    mesh = {"slabs": args.slabs, "amplitude_bounds": [str(lo), str(hi)]}
    emit(
        {"status": "ready", "seed_seconds": round(time.monotonic() - start, 3), **mesh}
    )
    left = None
    for index in range(args.start, args.stop):
        if args.seconds and time.monotonic() - start >= args.seconds:
            emit({"status": "timeout", "next_slab": index, **mesh})
            return 124
        begin = time.monotonic()
        try:
            if left is None:
                a = lo + (hi - lo) * Q(index, args.slabs)
                left = certify_node(a, seed(a))
            b = lo + (hi - lo) * Q(index + 1, args.slabs)
            right = certify_node(b, seed(b))
            certificate = validate_slab(left, right, seed, args.parts)
            attached_left = index == 0 and not args.skip_anchors
            attached_right = index + 1 == args.slabs and not args.skip_anchors
            if attached_left:
                attach(left, "critical")
            if attached_right:
                attach(right, "upper")
        except ArithmeticError as error:
            emit(
                {
                    "status": "verification_inconclusive",
                    "index": index,
                    "condition": str(error),
                    "seconds": round(time.monotonic() - begin, 3),
                    **mesh,
                }
            )
            return 2
        emit(
            {
                "status": "certified",
                "index": index,
                "endpoints": [str(left.amplitude), str(right.amplitude)],
                "node_digests": [left.digest, right.digest],
                "node_witnesses": [left.witness, right.witness],
                "critical_attachment": attached_left,
                "upper_attachment": attached_right,
                "seconds": round(time.monotonic() - begin, 3),
                **mesh,
                **certificate,
            }
        )
        left = right
    emit({"status": "shard_completed", "start": args.start, "stop": args.stop, **mesh})
    return 0


def assemble(paths):
    lo_raw, hi_raw = read_bounds()
    expected = [str(Q(lo_raw, SCALE)), str(Q(hi_raw, SCALE))]
    records = {}
    slabs = None
    for path in paths:
        for line in Path(path).read_text().splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            if row["status"] != "certified":
                continue
            if slabs is None:
                slabs = row["slabs"]
            if row["slabs"] != slabs or row["amplitude_bounds"] != expected:
                raise ValueError("mismatched partition")
            index = row["index"]
            if not 0 <= index < slabs or index in records:
                raise ValueError("duplicate or out-of-range slab")
            step = (Q(expected[1]) - Q(expected[0])) / slabs
            if [Q(x) for x in row["endpoints"]] != [
                Q(expected[0]) + step * i for i in (index, index + 1)
            ]:
                raise ValueError("incorrect endpoint grid")
            tokens = list(
                zip(
                    row["endpoints"],
                    row["node_witnesses"],
                    row["node_digests"],
                    strict=True,
                )
            )
            if len(tokens) != 2:
                raise ValueError("a slab must supply two endpoint witnesses")
            for endpoint, witness, digest in tokens:
                radius, coordinates = witness
                if (
                    type(radius) is not int
                    or radius <= 0
                    or len(coordinates) != dbl.SIZE
                    or any(type(x) is not int for x in coordinates)
                ):
                    raise ValueError("invalid fixed-amplitude uniqueness box")
                token = [endpoint, radius, coordinates]
                if (
                    hashlib.sha256(
                        json.dumps(token, separators=(",", ":")).encode()
                    ).hexdigest()
                    != digest
                ):
                    raise ValueError("endpoint witness digest mismatch")
            records[index] = row
    if not records:
        raise ValueError("no certified slabs")
    for index, row in records.items():
        if (
            index + 1 in records
            and row["node_witnesses"][1] != records[index + 1]["node_witnesses"][0]
        ):
            raise ValueError(
                f"adjacent slabs disagree on shared endpoint at {index + 1}"
            )
    missing = sorted(set(range(slabs)) - records.keys())
    attached = bool(
        0 in records
        and slabs - 1 in records
        and records[0]["critical_attachment"]
        and records[slabs - 1]["upper_attachment"]
    )
    emit(
        {
            "status": "bridge_certified" if not missing and attached else "partial",
            "slabs": slabs,
            "certified_slabs": len(records),
            "missing": missing,
            "anchors_attached": attached,
            "amplitude_bounds": expected,
            "gain_slope_lower": str(
                min(Q(row["gain_slope_lower"]) for row in records.values())
            ),
        }
    )
    return 0 if not missing and attached else 3


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    certify = sub.add_parser("certify")
    certify.add_argument("--slabs", type=int, default=192)
    certify.add_argument("--start", type=int, required=True)
    certify.add_argument("--stop", type=int, required=True)
    certify.add_argument("--parts", type=int, default=4)
    certify.add_argument("--seconds", type=float, default=0)
    certify.add_argument("--skip-anchors", action="store_true")
    join = sub.add_parser("assemble")
    join.add_argument("paths", nargs="+")
    args = parser.parse_args()
    if args.command == "assemble":
        return assemble(args.paths)
    if (
        not 0 <= args.start < args.stop <= args.slabs
        or not 1 <= args.parts <= 32
        or args.seconds < 0
    ):
        parser.error("invalid shard slice, subdivision count, or time cap")
    return run(args)


if __name__ == "__main__":
    sys.exit(main())

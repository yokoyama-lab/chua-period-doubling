#!/usr/bin/env python3
"""Certify the spectrum or period derivative of the validated primary branch."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

import certify_flip as flip
import certify_orbit as orbit
import certify_primary_branch as primary
import continuation as cont
from dyadic import ONE, SCALE, ZERO, Interval, ceildiv, dot, exp_series, identity, point


ROOT = Path(__file__).resolve().parent
PARTITION = ROOT / "continuation" / "full"
BRANCH = ROOT / "primary_full_certificate.json"
CRITICAL = (Q("15.2820307"), Q("15.2820310"))


def critical_slope():
    critical, augmented_inverse, *_ = flip.certify_zero(
        json.loads(flip.INPUT.read_text())
    )
    center = flip.midpoints(critical)
    gain = center[-1]
    offsets = Interval(-SCALE // 2**22, SCALE // 2**22)
    gain_range = gain + offsets
    low, high = map(point, CRITICAL)
    if not (
        gain_range.lo <= low.lo <= low.hi < critical[-1].lo
        and critical[-1].hi < high.lo <= high.hi <= gain_range.hi
    ):
        raise ArithmeticError("chosen critical window is not inside the local tube")
    inverse = flip.primary_preconditioner(augmented_inverse)
    tangent, radius, _, _ = primary.interval_tube(center[:-1], inverse, gain, offsets)
    error = Interval(-radius, radius)
    expected = flip.add(center[:-1], flip.scale(critical[-1] - gain, tangent))
    if flip.row_norm(flip.add(critical[:-1], flip.scale(-ONE, expected))) > radius:
        raise ArithmeticError(
            "local tube does not contain the certified critical orbit"
        )
    enclosure = flip.add(
        flip.add(center[:-1], flip.scale(offsets, tangent)), [error] * flip.N
    )
    _, jacobian, _ = flip.flip_system(enclosure + [gain_range])
    q_prime = flip.solve_linear(
        inverse,
        [row[:-1] for row in jacobian[:-1]],
        [-row[-1] for row in jacobian[:-1]],
    )
    slope = jacobian[-1][-1] + dot(jacobian[-1][:-1], q_prime)
    if slope.hi >= 0:
        raise ArithmeticError(
            f"strictly negative critical slope not verified: {flip.bounds(slope)}"
        )
    matrices, _, _ = flip.dynamics(gain_range)
    divergence = sum(
        (
            sum((matrix[i][i] for i in range(3)), ZERO) * duration
            for matrix, duration in zip(matrices, enclosure[3::4], strict=True)
        ),
        ZERO,
    )
    determinant = exp_series([[divergence]])[0][0]
    if not 0 < determinant.lo <= determinant.hi < SCALE:
        raise ArithmeticError("critical determinant is not enclosed in (0,1)")
    return {"G_prime": flip.bounds(slope), "det": flip.bounds(determinant)}


def restrict(predictors, old_left, old_right, left, right):
    origin = (left + right - old_left - old_right) / (old_right - old_left)
    scale = (right - left) / (old_right - old_left)
    transform = cont.Model(point(origin), (point(scale),) + cont.ZEROS[1:])
    out = []
    for model in predictors:
        value = cont.MZERO
        for coefficient in reversed((model.a,) + model.coefficients):
            value = cont.Model(coefficient) + transform * value
        out.append(value)
    return out


def tight_tube(predictors, gain):
    residual, columns = cont.system(predictors, gain)
    inverse = cont.inverse_candidate(columns)
    entries = list(enumerate(residual))
    correction = [cont.left_multiply(row, entries) for row in inverse]
    defect = max(x.hull().abs_bound() for x in correction)
    trial_radius = max(2 * defect, SCALE // 2**26)
    error = Interval(-trial_radius, trial_radius)
    _, columns = cont.system(
        [cont.Model(x.a, x.coefficients, error) for x in predictors], gain
    )
    contraction = max(
        sum(
            ((cont.MONE if i == j else cont.MZERO) - cont.left_multiply(row, column))
            .hull()
            .abs_bound()
            for j, column in enumerate(columns)
        )
        for i, row in enumerate(inverse)
    )
    if defect * SCALE + contraction * trial_radius >= trial_radius * SCALE:
        raise ArithmeticError(
            "parameter restriction failed to validate the shooting tube"
        )
    radius = ceildiv(defect * SCALE, SCALE - contraction)
    error_bound = ceildiv(radius * contraction, SCALE)
    # x = q_pred - R F(q_pred) + e; the contraction bounds ||e|| directly.
    corrected = [x - y for x, y in zip(predictors, correction, strict=True)]
    tube = [
        cont.Model(x.a, x.coefficients, x.error + Interval(-error_bound, error_bound))
        for x in corrected
    ]
    return tube, inverse, contraction


def character(predictors, left, right):
    gain = cont.Model(
        point((left + right) / 2), (point((right - left) / 2),) + cont.ZEROS[1:]
    )
    tube, _, _ = tight_tube(predictors, gain)
    monodromy = [[cont.Model(x) for x in row] for row in identity(3)]
    divergence = cont.MZERO
    for j, (diode, active, _) in enumerate(orbit.SEGMENTS):
        matrix = [
            cont.parameterized(a, b, gain)
            for a, b in zip(
                orbit.field(diode, active, Q(0)),
                orbit.field(diode, active, Q(1)),
                strict=True,
            )
        ]
        duration = tube[4 * j + 3]
        exponential = cont.flow(matrix, duration)
        monodromy = cont.matmul([row[:3] for row in exponential[:3]], monodromy)
        divergence += sum((matrix[i][i] for i in range(3)), cont.MZERO) * duration
    delta = exp_series([[divergence.hull()]])[0][0]
    if delta.lo <= 0 or delta.hi >= SCALE:
        raise ArithmeticError("Liouville determinant not enclosed in (0,1)")
    # The full flow fixes its velocity direction. On the quotient it acts as DP.
    full_trace = sum((monodromy[i][i] for i in range(3)), cont.MZERO).hull()
    return full_trace + delta, delta


def gain_derivative(tube, gain):
    """Enclose the partial derivative of the shooting residual at fixed q."""
    residual = [cont.MZERO] * flip.N
    guards_at_zero = orbit.guard_rows(Q(0))
    guards_at_one = orbit.guard_rows(Q(1))
    for j, (diode, active, end_surface) in enumerate(orbit.SEGMENTS):
        i, k = 4 * j, (4 * j + 4) % flip.N
        before = orbit.field(diode, active, Q(0))
        after = orbit.field(diode, active, Q(1))
        slope = [
            [cont.Model(point(b - a)) for a, b in zip(x, y, strict=True)]
            for x, y in zip(before, after, strict=True)
        ]
        if any(x != cont.MZERO for row in slope for x in row):
            matrix = [
                cont.parameterized(x, y, gain)
                for x, y in zip(before, after, strict=True)
            ]
            block = [a + b for a, b in zip(matrix, slope, strict=True)]
            block += [[cont.MZERO] * 4 + row for row in matrix]
            # The top-right block of exp([M M_lambda; 0 M] t) differentiates exp(Mt).
            exponential = cont.flow(block, tube[i + 3])
            residual[i : i + 3] = cont.matvec(
                [row[4:] for row in exponential[:3]], tube[i : i + 3] + [cont.MONE]
            )
        guard_slope = [
            cont.Model(point(y - x))
            for x, y in zip(
                guards_at_zero[end_surface], guards_at_one[end_surface], strict=True
            )
        ]
        residual[i + 3] = cont.dot(guard_slope, tube[k : k + 3] + [cont.MONE])
    return residual


def period_slope(predictors, left, right):
    gain = cont.Model(
        point((left + right) / 2), (point((right - left) / 2),) + cont.ZEROS[1:]
    )
    tube, inverse, contraction = tight_tube(predictors, gain)
    _, columns = cont.system(tube, gain)
    partial = gain_derivative(tube, gain)
    predicted = []
    for model in predictors:
        c = [
            x * point(2 * i / (right - left))
            for i, x in enumerate(model.coefficients, 1)
        ]
        predicted.append(cont.Model(c[0], tuple(c[1:] + [ZERO])))

    # For e = q' - q_pred', J e = -v with v = F_lambda + J q_pred'.
    for derivative, column in zip(predicted, columns, strict=True):
        for row, value in column:
            partial[row] += value * derivative
    entries = list(enumerate(partial))
    defect = max(cont.left_multiply(row, entries).hull().abs_bound() for row in inverse)
    radius = ceildiv(defect * SCALE, SCALE - contraction)
    # Bound the linear functional summing durations directly, keeping common gain dependence.
    durations = [sum(c, ZERO) for c in zip(*inverse[3::4], strict=True)]
    period = sum(predicted[3::4], cont.MZERO) - cont.left_multiply(durations, entries)
    contraction_sum = sum(
        (
            (
                (cont.MONE if (j % 4) == 3 else cont.MZERO)
                - cont.left_multiply(durations, column)
            )
            .hull()
            .abs_bound()
        )
        for j, column in enumerate(columns)
    )
    remainder = ceildiv(radius * contraction_sum, SCALE)
    return period.hull() + Interval(-remainder, remainder)


def verify(first, last, max_depth, limit, quantity="spectrum"):
    branch_bytes = BRANCH.read_bytes()
    branch = json.loads(branch_bytes)
    if branch["status"] != "complete" or branch["included_anchors"] != [
        "15.3",
        "critical",
        "figure6",
    ]:
        raise ValueError("a complete three-anchor branch certificate is required")
    outputs = []
    slope = None

    def resolve(predictors, a, b, left, right, depth):
        nonlocal slope
        base = {"range": [str(left), str(right)]}
        if quantity == "spectrum" and CRITICAL[0] <= left and right <= CRITICAL[1]:
            if slope is None:
                slope = critical_slope()
            outputs.append(base | {"status": "critical"} | slope)
            return
        why = None
        try:
            model = (
                predictors
                if (a, b) == (left, right)
                else restrict(predictors, a, b, left, right)
            )
            if quantity == "spectrum":
                g, determinant = character(model, left, right)
                fields = {"G": flip.bounds(g), "det": flip.bounds(determinant)}
            else:
                g = period_slope(model, left, right)
                fields = {"T_prime": flip.bounds(g)}
        except ArithmeticError as exc:
            why = str(exc)
        else:
            expected = 1 if quantity == "period" or right <= CRITICAL[0] else -1
            sign = 1 if g.lo > 0 else -1 if g.hi < 0 else 0
            if sign:
                outputs.append(
                    base
                    | {"status": "complete" if sign == expected else "counterexample"}
                    | fields
                )
                return
            why = f"{quantity} enclosure includes zero: {flip.bounds(g)}"
        if depth == max_depth:
            outputs.append(base | {"status": "unresolved", "reason": why})
            return
        mid = (left + right) / 2
        resolve(predictors, a, b, left, mid, depth + 1)
        resolve(predictors, a, b, mid, right, depth + 1)

    chunks = [x for x in branch["chunks"] if first <= x["chunk"] < last]
    if [x["chunk"] for x in chunks] != list(range(first, last)):
        raise ValueError("branch partition is missing or out of order")
    expected_slabs = sum(x["summary"]["intervals"] for x in chunks)
    completed_slabs = 0
    for chunk in chunks:
        index = chunk["chunk"]
        path = PARTITION / f"chunk-{index}.json"
        evidence = path.read_bytes()
        if hashlib.sha256(evidence).hexdigest() != chunk["candidate_sha256"]:
            raise ValueError(f"{path} differs from the certified branch data")
        data = json.loads(evidence)
        nodes = {Q(k): v for k, v in data["nodes"].items()}
        for a, b in [list(map(Q, cell)) for cell in data["intervals"]]:
            if limit is not None and completed_slabs >= limit:
                break
            predictors = cont.from_samples(*cont.sample_centers(a, b, nodes))
            cuts = [
                a,
                *(x for x in CRITICAL if quantity == "spectrum" and a < x < b),
                b,
            ]
            for left, right in zip(cuts, cuts[1:]):
                resolve(predictors, a, b, left, right, 0)
            completed_slabs += 1
    statuses = {item["status"] for item in outputs}
    ranges = [tuple(map(Q, item["range"])) for item in outputs]
    if (
        not ranges
        or ranges[0][0] != Q(first, 40)
        or any(b != c for (_, b), (c, _) in zip(ranges, ranges[1:]))
    ):
        raise ValueError("spectrum results do not cover a continuous interval")
    full_partition = completed_slabs == expected_slabs
    if full_partition and ranges[-1][1] != Q(last, 40):
        raise ValueError("spectrum results do not cover the requested partition")
    report = {
        "status": (
            "counterexample"
            if "counterexample" in statuses
            else "unresolved"
            if "unresolved" in statuses
            else "complete"
        ),
        "range": [str(ranges[0][0]), str(ranges[-1][1])],
        "quantity": quantity,
        "chunks_requested": [first, last],
        "full_partition": full_partition,
        "branch_certificate_sha256": hashlib.sha256(branch_bytes).hexdigest(),
        "candidate_slabs_executed": completed_slabs,
        "critical_window": list(map(str, CRITICAL)),
        "pieces": outputs,
    }
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=600)
    parser.add_argument("--last", type=int, default=612)
    parser.add_argument("--max-depth", type=int, default=6)
    parser.add_argument("--limit-slabs", type=int)
    parser.add_argument(
        "--quantity", choices=["spectrum", "period"], default="spectrum"
    )
    args = parser.parse_args()
    if not (
        600 <= args.first < args.last <= 612
        and args.max_depth >= 0
        and (args.limit_slabs is None or args.limit_slabs > 0)
    ):
        parser.error("invalid verification scope")
    report = verify(
        args.first, args.last, args.max_depth, args.limit_slabs, args.quantity
    )
    print(json.dumps(report, indent=2))
    sys.exit(report["status"] != "complete")


if __name__ == "__main__":
    main()

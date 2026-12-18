#!/usr/bin/env python3
"""Certify attracting cycles over safety-boundary and gain intervals."""

import argparse
import json
from fractions import Fraction as Q

import certify_flip as flip
import certify_orbit as orbit
import continuation as cont
from certify_doubled_branch import reciprocal_model
from dyadic import (
    Interval,
    ONE,
    SCALE,
    ZERO,
    ceildiv,
    dot,
    identity,
    matrix_exp,
    matvec,
    point,
)
from global_return_jet import preconditioned_error


def evaluate(
    states, matrices, slopes, surfaces, segments, *, parameter_derivative=False
):
    """Enclose F, dF/dq and the derivative supplied by slopes and surfaces."""
    n = len(states)
    residual, partial = [ZERO] * n, [ZERO] * n
    jac = [[ZERO] * n for _ in range(n)]
    for j, ((_, _, event), matrix, slope) in enumerate(
        zip(segments, matrices, slopes, strict=True)
    ):
        i, k = 4 * j, (4 * j + 4) % n
        source = states[i : i + 3] + [ONE]
        target = states[k : k + 3] + [ONE]
        duration = states[i + 3]
        flow = matrix_exp(matrix, duration)
        moved = matvec(flow, source)
        velocity = matvec(matrix, moved)
        g, dg = surfaces[event]
        if parameter_derivative:
            variation = matvec(
                flip.flow_parameter_derivative(matrix, slope, duration), source
            )
        for c in range(3):
            residual[i + c] = moved[c] - target[c]
            if parameter_derivative:
                partial[i + c] = variation[c]
            jac[i + c][i : i + 3] = flow[c][:3]
            jac[i + c][i + 3] = velocity[c]
            jac[i + c][k + c] = -ONE
        residual[i + 3] = dot(g, target)
        if parameter_derivative:
            partial[i + 3] = dot(dg, target)
        jac[i + 3][k : k + 3] = g[:3]
    return residual, jac, partial


def shooting_models(center, slope, radii, gain, anchor, width, segments):
    h = Interval(width, width)
    state = [
        cont.Model(x, (h * y, ZERO, ZERO, ZERO), Interval(-r, r))
        for x, y, r in zip(center, slope, radii, strict=True)
    ]
    source, _, surfaces = flip.boundary_dynamics(gain, anchor)
    generators, guards = [], []
    offset = cont.Model(anchor * gain, (h * gain, ZERO, ZERO, ZERO))
    for j, (_, active, event) in enumerate(segments):
        matrix = [[cont.Model(x) for x in row] for row in source[j % len(source)]]
        guard = [cont.Model(x) for x in surfaces[event][0]]
        if active:
            matrix[2][3] = offset
        if event == "filter":
            guard[3] = offset
        generators.append(matrix)
        guards.append(guard)
    return state, generators, guards


def predictor_defect(center, slope, gain, anchor, width, segments, inverse):
    # The Taylor variable denotes (H-H0)/h. All stages share this variable,
    # so the small first-order residual after preconditioning is preserved.
    state, generators, guards = shooting_models(
        center, slope, [0] * len(center), gain, anchor, width, segments
    )
    residual = []
    for j, (matrix, row) in enumerate(zip(generators, guards, strict=True)):
        i, k = 4 * j, (4 * j + 4) % len(state)
        source = state[i : i + 3] + [cont.MONE]
        target = state[k : k + 3] + [cont.MONE]
        moved = cont.matvec(cont.flow(matrix, state[i + 3]), source)
        residual.extend(x - y for x, y in zip(moved[:3], target[:3], strict=True))
        residual.append(cont.dot(row, target))
    entries = list(enumerate(residual))
    return [cont.left_multiply(row, entries).hull().abs_bound() for row in inverse]


def certified_trace(center, slope, radii, gain, anchor, width, segments):
    # Keep the common boundary variation through the return product.
    state, generators, guards = shooting_models(
        center, slope, radii, gain, anchor, width, segments
    )
    product = [[cont.Model(x) for x in row] for row in identity(3)]
    for j, (matrix, row) in enumerate(zip(generators, guards, strict=True)):
        i, k = 4 * j, (4 * j + 4) % len(state)
        terminal = state[k : k + 3] + [cont.MONE]
        normal = row[:3]
        velocity = cont.matvec(matrix, terminal)[:3]
        inverse = reciprocal_model(cont.dot(normal, velocity))
        projection = [
            [cont.Model(x) - v * n * inverse for x, n in zip(row, normal, strict=True)]
            for row, v in zip(identity(3), velocity, strict=True)
        ]
        transition = cont.flow(matrix, state[i + 3])
        product = cont.matmul(
            cont.matmul(projection, [row[:3] for row in transition[:3]]), product
        )
    return (product[0][0] + product[2][2]).hull()


def certify(case, width_bits, gain_width_bits=None):
    gain_q, data, copies, reference_bits = case
    nominal_gain = point(gain_q)
    gain_width = SCALE >> gain_width_bits if gain_width_bits is not None else 0
    gain_offset = Interval(-gain_width, gain_width)
    gain = nominal_gain + gain_offset
    anchor = point(orbit.BOUNDARY)
    width = SCALE >> width_bits
    offsets = Interval(-width, width)
    boundary = anchor + offsets
    nominal = flip.boundary_dynamics(nominal_gain, anchor)
    matrices, slopes, surfaces = flip.boundary_dynamics(gain, boundary)
    segments = orbit.SEGMENTS * copies
    matrices, slopes = matrices * copies, slopes * copies

    reference, reference_radius, _, _ = orbit.check_shooting(
        data, gain_q, segments, radius_bits=reference_bits
    )
    center = flip.midpoints(reference)
    inverse = [
        [point(Q(x, data["scale"])) for x in row] for row in data["preconditioner"]
    ]
    residual, jac, partial = evaluate(
        center,
        nominal[0] * copies,
        nominal[1] * copies,
        nominal[2],
        segments,
        parameter_derivative=True,
    )
    slope = flip.midpoints(
        flip.solve_linear(inverse, jac, [-entry for entry in partial])
    )
    predictor = flip.add(center, flip.scale(offsets, slope))
    defect = predictor_defect(
        center, slope, nominal_gain, anchor, width, segments, inverse
    )
    trace_center = center
    if gain_width_bits is not None:
        # The H dependence stays in one Taylor variable. To preserve
        # cancellation in the residual from the gain direction, integrate
        # R(F_q t_gain + F_gain) along the affine gain predictor.
        center_gain = flip.dynamics(nominal_gain, boundary=anchor)
        _, _, partial_gain = evaluate(
            center,
            center_gain[0] * copies,
            center_gain[1] * copies,
            center_gain[2],
            segments,
            parameter_derivative=True,
        )
        gain_slope = flip.midpoints(
            flip.solve_linear(inverse, jac, [-entry for entry in partial_gain])
        )
        trace_center = flip.add(center, flip.scale(gain_offset, gain_slope))
        predictor = flip.add(trace_center, flip.scale(offsets, slope))
        varied = flip.dynamics(gain, boundary=boundary)
        _, predicted_jac, predicted_partial = evaluate(
            predictor,
            varied[0] * copies,
            varied[1] * copies,
            varied[2],
            segments,
            parameter_derivative=True,
        )
        growth = matvec(
            inverse, flip.add(matvec(predicted_jac, gain_slope), predicted_partial)
        )
        defect = [
            a + ceildiv(gain_width * g.abs_bound(), SCALE)
            for a, g in zip(defect, growth, strict=True)
        ]
    radii = [2 * max(d, 1) for d in defect]
    for _ in range(8):
        tube = flip.add(predictor, [Interval(-r, r) for r in radii])
        _, jac, _ = evaluate(tube, matrices, slopes, surfaces, segments)
        errors = preconditioned_error(jac, inverse)
        growth = [sum(a * r for a, r in zip(row, radii, strict=True)) for row in errors]
        if all(
            d * SCALE + g < r * SCALE
            for d, g, r in zip(defect, growth, radii, strict=True)
        ):
            break
        radii = [
            max(r, 1 + ceildiv(102 * (d * SCALE + g), 100 * SCALE))
            for d, g, r in zip(defect, growth, radii, strict=True)
        ]
    else:
        raise ArithmeticError("uniform orbit contraction not proved")
    contraction = max(ceildiv(g, r) for g, r in zip(growth, radii, strict=True))
    if max(radii) > reference_radius and min(radii) < reference_radius:
        # Refine the inclusion of the already-proved nominal root using
        # |root-center| ≤ |RF(center)| + |I-R F_q| |root-center|.
        _, reference_jac, _ = evaluate(
            reference, nominal[0] * copies, nominal[1] * copies, nominal[2], segments
        )
        error = preconditioned_error(reference_jac, inverse)
        offset = [value.abs_bound() for value in matvec(inverse, residual)]
        inclusion = [reference_radius] * len(center)
        for _ in range(12):
            inclusion = [
                min(
                    r,
                    a
                    + ceildiv(
                        sum(e * q for e, q in zip(row, inclusion, strict=True)), SCALE
                    ),
                )
                for r, a, row in zip(inclusion, offset, error, strict=True)
            ]
        if any(e > r for e, r in zip(inclusion, radii, strict=True)):
            raise ArithmeticError(
                f"nominal shooting inclusion unproved at gain {gain_q}"
            )

    counts, _ = orbit.check_guard_enclosures(
        tube,
        matrices,
        {name: row for name, (row, _) in surfaces.items()},
        segments,
        degree=20,
        filter_concavity=True,
    )
    trace = certified_trace(trace_center, slope, radii, gain, anchor, width, segments)
    divergence = sum(
        (
            sum((m[i][i] for i in range(3)), ZERO) * duration
            for m, duration in zip(matrices, tube[3::4], strict=True)
        ),
        ZERO,
    )
    if trace.abs_bound() >= SCALE or divergence.hi >= 0:
        raise ArithmeticError(
            f"strict Jury inequalities unproved at gain {gain_q}: trace {flip.bounds(trace)}"
        )
    margin = min(
        (tube[4 * index + 2] - boundary).lo
        for index in range(0, len(segments), flip.N // 4)
    )
    if margin <= 0:
        raise ArithmeticError("section safety margin unproved")
    if orbit.check_itinerary(segments) != copies:
        raise ArithmeticError("filter activation count changed")
    active = [4 * j for j, (_, flag, _) in enumerate(segments) if flag]
    if len(active) == 2 and all(
        (tube[active[0] + i] - tube[active[1] + i]).lo
        <= 0
        <= (tube[active[0] + i] - tube[active[1] + i]).hi
        for i in range(3)
    ):
        raise ArithmeticError("distinct filter entries unproved")
    result = {
        "gain_exact": str(gain_q),
        "segments": len(segments),
        "period": flip.bounds(sum(tube[3::4], ZERO)),
        "weighted_contraction_upper": orbit.upper(contraction),
        "section_safety_margin_lower": orbit.decimal_bound(margin, False),
        "return_trace": flip.bounds(trace),
        "integral_divergence": flip.bounds(divergence),
        "guard_cover_cells": counts,
    }
    if gain_width_bits is not None:
        exact_width = Q(gain_width, SCALE)
        result["gain_interval_exact"] = [
            str(gain_q - exact_width),
            str(gain_q + exact_width),
        ]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width-bits", type=int, default=27)
    parser.add_argument("--gain-width-bits", type=int)
    args = parser.parse_args()
    if not 1 <= args.width_bits <= 128:
        parser.error("--width-bits must be between 1 and 128")
    if args.gain_width_bits is not None and not 1 <= args.gain_width_bits <= 128:
        parser.error("--gain-width-bits must be between 1 and 128")
    h = Q(1, 2**args.width_bits)
    candidates = json.loads((orbit.OUTPUT / "gain_data.json").read_text())["candidates"]
    cases = [
        (orbit.DEFAULT_GAIN, json.loads(orbit.INPUT.read_text()), 1, 28),
        (Q(76, 5), candidates[0], 1, 28),
        (Q(153, 10), candidates[2], 2, 40),
    ]
    result = {
        "boundary_interval_exact": [str(orbit.BOUNDARY - h), str(orbit.BOUNDARY + h)],
        "boundary_half_width_exact": f"2^-{args.width_bits}",
        "attracting_cycles": [
            certify(case, args.width_bits, args.gain_width_bits) for case in cases
        ],
    }
    if args.gain_width_bits is not None:
        result["gain_half_width_exact"] = f"2^-{args.gain_width_bits}"
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

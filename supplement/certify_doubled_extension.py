#!/usr/bin/env python3
"""Enclose the doubled shooting branch near each of its certified anchors."""

import argparse
import json
from fractions import Fraction as Q

import certify_doubled_branch as dbl
import certify_flip as flip
import certify_orbit as orbit
import continuation as cont
from dyadic import (
    ZERO,
    ONE,
    SCALE,
    Interval,
    ceildiv,
    identity,
    matmul,
    matrix_exp,
    matvec,
    point,
)


def upper_anchor():
    data = json.loads((orbit.OUTPUT / "gain_data.json").read_text())["candidates"][2]
    gain = Q(153, 10)
    segments = orbit.SEGMENTS * 2
    original, *_ = orbit.check_shooting(data, gain, segments, radius_bits=40)
    unit = SCALE // data["scale"]
    center = [Interval(x * unit, x * unit) for x in data["center"]]
    inverse = [
        [Interval(x * unit, x * unit) for x in row] for row in data["preconditioner"]
    ]
    for _ in range(3):
        residual, _ = orbit.enclosure(center, gain, segments)
        center = flip.midpoints(
            flip.add(center, flip.scale(-ONE, matvec(inverse, residual)))
        )
    refined = {
        "scale": SCALE,
        "center": [x.lo for x in center],
        "preconditioner": [[x.lo for x in row] for row in inverse],
    }
    states, *_ = orbit.check_shooting(refined, gain, segments, radius_bits=72)
    if any(
        not x.lo <= y.lo <= y.hi <= x.hi for x, y in zip(original, states, strict=True)
    ):
        raise ArithmeticError(
            "refined anchor does not lie in its original uniqueness box"
        )
    maps = []
    for j, (mode, active, surface) in enumerate(segments):
        i, k = 4 * j, 4 * (j + 1) % (2 * dbl.N)
        matrix = [[point(x) for x in row] for row in orbit.field(mode, active, gain)]
        guard = [point(x) for x in orbit.guard_rows(gain)[surface][:3]]
        transition = matrix_exp(matrix, states[i + 3])
        maps.append(
            flip.switch_matrix(states[k : k + 3] + [ONE], matrix, transition, guard)[-1]
        )
    (a, b), (c, d) = orbit.return_derivative(maps)
    determinant = a * d - b * c
    if (
        min(
            (ONE + a + d + determinant).lo,
            (ONE - a - d + determinant).lo,
            (ONE - determinant).lo,
        )
        <= 0
    ):
        raise ArithmeticError("stability of the independent anchor was not proved")
    first, second = states[: dbl.N], states[dbl.N :]
    if (first[0] - second[0]).hi < 0:
        first, second = second, first
    difference = [x - y for x, y in zip(first, second, strict=True)]
    if difference[0].lo <= 0:
        raise ArithmeticError("the certified halves cannot be oriented by section x")
    amplitude = difference[0].div_nat(2)
    mean = [(x + y).div_nat(2) for x, y in zip(first, second, strict=True)]
    normalized = flip.scale(difference[0].reciprocal(), difference)
    # Algebraic cancellation is exact in the normalization row.
    normalized[0] = ONE
    return amplitude, mean + normalized + [point(gain)]


def polynomial(value):
    return cont.Model(value)


def predictor(center, tangent, squared, anchor_squared):
    offset = squared - polynomial(anchor_squared)
    return [
        polynomial(x) + offset.scale(v) for x, v in zip(center, tangent, strict=True)
    ]


def residual_model(state, squared):
    gain = state[-1]
    residual = [cont.MZERO] * dbl.SIZE
    rows0 = orbit.guard_rows(Q(0))
    rows1 = orbit.guard_rows(Q(1))
    for j, (diode, active, surface) in enumerate(orbit.SEGMENTS):
        i, k = 4 * j, 4 * (j + 1) % dbl.N
        h, next_d = i + dbl.N, k + dbl.N
        matrix = [
            cont.parameterized(a, b, gain)
            for a, b in zip(
                orbit.field(diode, active, Q(0)),
                orbit.field(diode, active, Q(1)),
                strict=True,
            )
        ]
        guard = cont.parameterized(rows0[surface], rows1[surface], gain)
        q = state[i : i + 3] + [cont.MONE]
        d = state[h : h + 3] + [cont.MZERO]
        next_mean = state[k : k + 3] + [cont.MONE]
        next_difference = state[next_d : next_d + 3] + [cont.MZERO]
        even, odd = dbl.model_even_and_odd(matrix, state[h + 3], squared)
        flow = cont.flow(matrix, state[i + 3])
        a, b = cont.matmul(flow, even), cont.matmul(flow, odd)
        aq, bd = cont.matvec(a, q), cont.matvec(b, d)
        bq, ad = cont.matvec(b, q), cont.matvec(a, d)
        for c in range(3):
            residual[i + c] = aq[c] + squared * bd[c] - next_mean[c]
            residual[h + c] = (
                bq[c] + ad[c] + (next_difference[c] if k == 0 else -next_difference[c])
            )
        residual[i + 3] = cont.dot(guard, next_mean)
        residual[h + 3] = cont.dot(guard, next_difference)
    residual[-1] = state[dbl.N] - cont.MONE
    return residual


def inverse_candidate(jacobian):
    columns = [
        [(i, polynomial(x)) for i, x in enumerate(col) if x != ZERO]
        for col in zip(*jacobian, strict=True)
    ]
    return cont.inverse_candidate(columns)


def weights_for(error):
    # Propose a positive scaling. Only the subsequent integer checks use it.
    numerical = [[x.abs_bound() / SCALE for x in row] for row in error]
    state = [1.0] * len(error)
    for _ in range(14):
        state = [
            sum(a * x for a, x in zip(row, state, strict=True)) for row in numerical
        ]
        bound = max(state)
        if not bound:
            break
        state = [max(x / bound, 2**-16) for x in state]
    return [point(max(x, 2**-16)).lo for x in state]


def identity_error(inverse, jacobian):
    return [
        [x - y for x, y in zip(a, b, strict=True)]
        for a, b in zip(identity(len(jacobian)), matmul(inverse, jacobian), strict=True)
    ]


def norm(vector, weights):
    return max(
        ceildiv(x.abs_bound() * SCALE, weight)
        for x, weight in zip(vector, weights, strict=True)
    )


def matrix_norm(matrix, weights):
    return max(
        ceildiv(
            sum(x.abs_bound() * weight for x, weight in zip(row, weights, strict=True)),
            denominator,
        )
        for row, denominator in zip(matrix, weights, strict=True)
    )


def expand(center, radius, weights):
    return [
        x + Interval(-e, e)
        for x, w in zip(center, weights, strict=True)
        for e in (ceildiv(radius * w, SCALE),)
    ]


def slope_bound(inverse, jacobian, rhs, weights, contraction):
    center = flip.midpoints(matvec(inverse, rhs))
    residual = flip.add(rhs, flip.scale(-ONE, matvec(jacobian, center)))
    radius = ceildiv(
        norm(matvec(inverse, residual), weights) * SCALE, SCALE - contraction
    )
    return expand(center, radius, weights)[-1]


def physical(state, amplitude):
    mean = state[: dbl.N]
    difference = [x * amplitude for x in state[dbl.N : 2 * dbl.N]]
    return [x + y for x, y in zip(mean, difference, strict=True)] + [
        x - y for x, y in zip(mean, difference, strict=True)
    ]


def check_stability(state, amplitude):
    phases = physical(state, amplitude)
    gain = state[-1]
    product = [[polynomial(x) for x in row] for row in identity(3)]
    rows0, rows1 = orbit.guard_rows(Q(0)), orbit.guard_rows(Q(1))
    for j, (diode, active, surface) in enumerate(orbit.SEGMENTS * 2):
        i, k = 4 * j, 4 * (j + 1) % (2 * dbl.N)
        matrix = [
            cont.parameterized(a, b, gain)
            for a, b in zip(
                orbit.field(diode, active, Q(0)),
                orbit.field(diode, active, Q(1)),
                strict=True,
            )
        ]
        guard = cont.parameterized(rows0[surface], rows1[surface], gain)[:3]
        velocity = cont.matvec(matrix, phases[k : k + 3] + [cont.MONE])[:3]
        inverse = dbl.reciprocal_model(cont.dot(guard, velocity))
        projection = [
            [
                polynomial(entry) - v * n * inverse
                for entry, n in zip(row, guard, strict=True)
            ]
            for row, v in zip(identity(3), velocity, strict=True)
        ]
        transition = cont.flow(matrix, phases[i + 3])
        product = cont.matmul(
            cont.matmul(projection, [row[:3] for row in transition[:3]]), product
        )
    return (product[0][0] + product[2][2]).hull()


def propose_polynomial(center, tangent, anchor_squared, inverse, amplitude):
    samples = []
    for sample in (Q(-1), Q(-1, 2), Q(0), Q(1, 2), Q(1)):
        a = cont.value_at(amplitude, point(sample))
        squared = a * a
        values = flip.midpoints(
            flip.add(center, flip.scale(squared - anchor_squared, tangent))
        )
        for _ in range(3):
            residual = [
                r.hull()
                for r in residual_model(
                    list(map(polynomial, values)), polynomial(squared)
                )
            ]
            values = flip.midpoints(
                flip.add(values, flip.scale(-ONE, matvec(inverse, residual)))
            )
        samples.append([Q(x.lo, SCALE) for x in values])
    return cont.from_samples(*samples)


def verify(which, bits, order, pieces, *, endpoint_witness=None):
    if which == "critical":
        known_a, known_box = ZERO, dbl.known_origin()
        entry = json.loads(dbl.DATA.read_text())
        center = [Interval(x, x) for x in entry["center"]]
        inverse = [[Interval(x, x) for x in row] for row in entry["inverse"]]
    else:
        known_a, known_box = upper_anchor()
        center = flip.midpoints(known_box)
    known_p = known_a * known_a
    anchor_p = flip.midpoints([known_p])[0]
    _, jacobian, rhs = dbl.system(center, anchor_p)
    if which == "upper":
        inverse = inverse_candidate(jacobian)
    tangent = flip.midpoints(flip.solve_linear(inverse, jacobian, [-x for x in rhs]))
    step = SCALE // 2**bits
    middle = (known_a.lo + known_a.hi) // 2
    lower = 0 if which == "critical" else middle - step
    upper = step if which == "critical" else middle + step
    if lower < 0 or not lower <= known_a.lo <= known_a.hi <= upper:
        raise ArithmeticError("amplitude interval omits its anchor")
    amplitude = cont.Model(
        Interval((lower + upper) // 2, (lower + upper) // 2),
        (Interval((upper - lower) // 2, (upper - lower) // 2), ZERO, ZERO, ZERO),
    )
    squared = amplitude * amplitude
    predicted = (
        predictor(center, tangent, squared, anchor_p)
        if order == "linear"
        else propose_polynomial(center, tangent, anchor_p, inverse, amplitude)
    )
    s_anchor = (known_a - amplitude.a) * amplitude.coefficients[0].reciprocal()
    anchor_estimate = [cont.value_at(model, s_anchor) for model in predicted]
    hull = [x.hull() for x in predicted]
    _, jacobian, _ = dbl.system(hull, squared.hull())
    weights = weights_for(identity_error(inverse, jacobian))
    model_residual = list(enumerate(residual_model(predicted, squared)))
    defect = norm(
        [cont.left_multiply(row, model_residual).hull() for row in inverse], weights
    )
    anchor_defect = norm(
        [x - y for x, y in zip(known_box, anchor_estimate, strict=True)], weights
    )
    radius = max(3 * defect, anchor_defect, dbl.RADIUS_FLOOR)
    # Nonnegative radii are first proposed and then checked by contraction.
    enclosure = expand(hull, radius, weights)
    _, jacobian, rhs = dbl.system(enclosure, squared.hull())
    contraction = matrix_norm(identity_error(inverse, jacobian), weights)
    if defect * SCALE + contraction * radius >= radius * SCALE:
        raise ArithmeticError(
            f"weighted contraction failed: q={contraction / SCALE:g}, defect={defect / SCALE:g}, radius={radius / SCALE:g}"
        )

    model = [
        cont.Model(x.a, x.coefficients, x.error + Interval(-e, e))
        for x, w in zip(predicted, weights, strict=True)
        for e in (ceildiv(radius * w, SCALE),)
    ]
    if pieces == 1:
        slope = slope_bound(inverse, jacobian, [-x for x in rhs], weights, contraction)
    else:
        slopes = []
        for index in range(pieces):
            s_range = Interval(
                point(Q(2 * index, pieces) - 1).lo,
                point(Q(2 * (index + 1), pieces) - 1).hi,
            )
            enclosed = [cont.value_at(x, s_range) + x.error for x in model]
            rho_range = cont.value_at(squared, s_range) + squared.error
            _, small_jacobian, small_rhs = dbl.system(enclosed, rho_range)
            bound = matrix_norm(identity_error(inverse, small_jacobian), weights)
            if bound >= SCALE:
                raise ArithmeticError("derivative-subinterval contraction not proved")
            slopes.append(
                slope_bound(
                    inverse, small_jacobian, [-x for x in small_rhs], weights, bound
                )
            )
        slope = Interval(min(x.lo for x in slopes), max(x.hi for x in slopes))
    if slope.lo <= 0:
        raise ArithmeticError(f"gain derivative sign not proved: {flip.bounds(slope)}")
    # The absolute enclosure checks the physical event sequence and divergence.
    phases = physical([x.hull() for x in model], amplitude.hull())
    safety_margin = min((phases[i + 2] - point(orbit.BOUNDARY)).lo for i in (0, dbl.N))
    if safety_margin <= 0:
        raise ArithmeticError("both section points must lie in the safe set")
    gain = enclosure[-1]
    matrices, _, surfaces = flip.dynamics(gain)
    guards = {name: row for name, (row, _) in surfaces.items()}
    cells, _ = orbit.check_guard_enclosures(
        phases, matrices * 2, guards, orbit.SEGMENTS * 2, filter_concavity=True
    )
    entry = 4 * next(j for j, (_, active, _) in enumerate(orbit.SEGMENTS) if active)
    if all(x.lo <= 0 <= x.hi for x in enclosure[dbl.N + entry : dbl.N + entry + 3]):
        raise ArithmeticError("distinct filter entry not proved")
    divergence = sum(
        (
            sum((m[i][i] for i in range(3)), ZERO) * phases[4 * j + 3]
            for j, m in enumerate(matrices * 2)
        ),
        ZERO,
    )
    trace = check_stability(model, amplitude)
    if divergence.hi >= 0 or trace.lo <= -SCALE:
        raise ArithmeticError(
            f"stability exclusion failed: divergence={flip.bounds(divergence)}, trace={flip.bounds(trace)}"
        )
    # Each endpoint enclosure gives an inward gain bound. Monotonicity
    # ensures every gain between the two inward bounds is attained.
    gain_radius = ceildiv(radius * weights[-1], SCALE)
    first = cont.value_at(predicted[-1], -ONE) + Interval(-gain_radius, gain_radius)
    last = cont.value_at(predicted[-1], ONE) + Interval(-gain_radius, gain_radius)
    left_margin = (known_box[-1] - first).lo if lower else 0
    right_margin = (last - known_box[-1]).lo
    gain_lower = first.hi + (1 if not lower else 0)
    gain_upper = last.lo
    if not gain_lower < gain_upper or right_margin <= 0:
        raise ArithmeticError("gain endpoints not separated")
    if endpoint_witness is not None:
        boundary = ONE if which == "critical" else -ONE
        endpoint_witness.update(
            amplitude=upper if which == "critical" else lower,
            prediction=[cont.value_at(x, boundary) for x in predicted],
            radius=radius,
            weights=weights,
        )
    return {
        "anchor": which,
        "predictor": order,
        "derivative_subintervals": pieces,
        "amplitude_interval_outward": flip.bounds(amplitude.hull()),
        "amplitude_interval_dyadic_numerators": [lower, upper],
        "dyadic_denominator": SCALE,
        "gain_derivative": flip.bounds(slope),
        "gain_interval_inward": [
            orbit.upper(gain_lower),
            orbit.decimal_bound(gain_upper, False),
        ],
        "left_gain_margin_lower": orbit.decimal_bound(left_margin, False),
        "right_gain_margin_lower": orbit.decimal_bound(right_margin, False),
        "weighted_contraction_upper": orbit.upper(contraction),
        "trace": flip.bounds(trace),
        "integral_divergence": flip.bounds(divergence),
        "guard_cover_cells": sum(cells),
        "section_safety_margin_lower": orbit.decimal_bound(safety_margin, False),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("anchor", choices=("critical", "upper"))
    parser.add_argument("--bits", type=int)
    parser.add_argument("--predictor", choices=("linear", "quartic"), default="quartic")
    parser.add_argument(
        "--pieces", type=int, help="Subintervals for the gain derivative"
    )
    args = parser.parse_args()
    bits = (
        args.bits
        if args.bits is not None
        else {"critical": 14, "upper": 18}[args.anchor]
    )
    if not 1 <= bits <= 63:
        parser.error("--bits must be between 1 and 63")
    pieces = (
        args.pieces
        if args.pieces is not None
        else {"critical": 1, "upper": 4}[args.anchor]
    )
    if not 1 <= pieces <= 32:
        parser.error("--pieces must be between 1 and 32")
    print(json.dumps(verify(args.anchor, bits, args.predictor, pieces), indent=2))


if __name__ == "__main__":
    main()

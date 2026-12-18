#!/usr/bin/env python3
"""Verify a regularized shooting branch through a period doubling."""

import argparse
import json
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path

import certify_flip as flip
import certify_orbit as orbit
import continuation as cont
from dyadic import (
    ONE,
    SCALE,
    ZERO,
    Interval,
    dot,
    identity,
    inf_norm,
    matmul,
    matrix_exp,
    matvec,
    point,
)


N = flip.N
SIZE = 2 * N + 1
DATA = Path(__file__).with_name("doubled_data.json")
RADIUS_FLOOR = SCALE // 2**70


def matrix_scale(factor, matrix):
    return [flip.scale(factor, row) for row in matrix]


def matrix_add(a, b):
    return [flip.add(x, y) for x, y in zip(a, b, strict=True)]


def with_error(matrix, bound):
    return [[x + Interval(-bound, bound) for x in row] for row in matrix]


def even_and_odd(matrix, difference_time, amplitude_squared, *, parameter_derivative):
    """Return cosh(a M h) and sinh(a M h)/a, also at a = 0."""
    generator = matrix_scale(difference_time, matrix)
    squared = matmul(generator, generator)
    kernel = matrix_scale(amplitude_squared, squared)
    size = len(matrix)
    orders = 10
    even_term = odd_term = identity(size)
    even = odd = even_term
    even_delta = odd_delta = [[ZERO] * size for _ in range(size)]
    derivative_even = even_delta
    derivative_odd = odd_delta
    for j in range(1, orders + 1):
        e = point(Q(1, 2 * j * (2 * j - 1)))
        o = point(Q(1, 2 * j * (2 * j + 1)))
        if parameter_derivative:
            even_delta = matrix_scale(
                e, matrix_add(matmul(kernel, even_delta), matmul(squared, even_term))
            )
            odd_delta = matrix_scale(
                o, matrix_add(matmul(kernel, odd_delta), matmul(squared, odd_term))
            )
            derivative_even = matrix_add(derivative_even, even_delta)
            derivative_odd = matrix_add(derivative_odd, odd_delta)
        even_term = matrix_scale(e, matmul(kernel, even_term))
        odd_term = matrix_scale(o, matmul(kernel, odd_term))
        even = matrix_add(even, even_term)
        odd = matrix_add(odd, odd_term)
    # The tails in the series and the differentiated series are geometric
    # majorants after their first omitted term, all ratios below 1/2.
    square_norm = Q(inf_norm(squared), SCALE)
    rho = Q(amplitude_squared.abs_bound(), SCALE) * square_norm
    if rho > Q(1, 2):
        raise ArithmeticError("amplitude square exceeds the series bound")
    omitted = orders + 1
    even_tail = point(2 * rho**omitted / factorial(2 * omitted)).hi
    odd_tail = point(2 * rho**omitted / factorial(2 * omitted + 1)).hi
    even = with_error(even, even_tail)
    odd = matmul(generator, with_error(odd, odd_tail))
    if parameter_derivative:
        e = point(2 * omitted * square_norm * rho**orders / factorial(2 * omitted)).hi
        o = point(
            2 * omitted * square_norm * rho**orders / factorial(2 * omitted + 1)
        ).hi
        derivative_even = with_error(derivative_even, e)
        derivative_odd = matmul(generator, with_error(derivative_odd, o))
    return even, odd, derivative_even, derivative_odd


def phase_maps(matrix, slope, time, time_difference, squared):
    # Upper triangular block calculus packs the gain derivative into the
    # upper-right block. The lower block has the same generator.
    active = any(x != ZERO for row in slope for x in row)
    generator = matrix
    if active:
        generator = [a + b for a, b in zip(matrix, slope, strict=True)]
        generator += [[ZERO] * 4 + row for row in matrix]
    flow = matrix_exp(generator, time)
    even, odd, even_delta, odd_delta = even_and_odd(
        generator, time_difference, squared, parameter_derivative=True
    )
    a = matmul(flow, even)
    b = matmul(flow, odd)
    ap = matmul(flow, even_delta)
    bp = matmul(flow, odd_delta)
    ag = [row[4:] for row in a[:4]] if active else [[ZERO] * 4] * 4
    bg = [row[4:] for row in b[:4]] if active else [[ZERO] * 4] * 4
    return (
        [row[:4] for row in a[:4]],
        [row[:4] for row in b[:4]],
        ag,
        bg,
        [row[:4] for row in ap[:4]],
        [row[:4] for row in bp[:4]],
    )


def system(values, squared):
    """Mean shooting, amplitude-divided difference shooting, normalization."""
    matrices, slopes, surfaces = flip.dynamics(values[-1])
    residual = [ZERO] * SIZE
    jac = [[ZERO] * SIZE for _ in range(SIZE)]
    parameter = [ZERO] * SIZE
    for j, (_, _, surface) in enumerate(orbit.SEGMENTS):
        i, k = 4 * j, (4 * j + 4) % N
        h, next_difference = N + i, N + k
        orientation = -ONE if k == 0 else ONE
        q = values[i : i + 3] + [ONE]
        d = values[h : h + 3] + [ZERO]
        next_q = values[k : k + 3] + [ONE]
        next_d = values[next_difference : next_difference + 3] + [ZERO]
        matrix = matrices[j]
        guard, guard_delta = surfaces[surface]
        a, b, ag, bg, ap, bp = phase_maps(
            matrix, slopes[j], values[i + 3], values[h + 3], squared
        )
        avg = flip.add(matvec(a, q), flip.scale(squared, matvec(b, d)))
        diff = flip.add(matvec(b, q), matvec(a, d))
        avg_t = matvec(matrix, avg)
        diff_t = matvec(matrix, diff)
        avg_g = flip.add(matvec(ag, q), flip.scale(squared, matvec(bg, d)))
        diff_g = flip.add(matvec(bg, q), matvec(ag, d))
        avg_p = flip.add(
            flip.add(matvec(ap, q), matvec(b, d)), flip.scale(squared, matvec(bp, d))
        )
        diff_p = flip.add(matvec(bp, q), matvec(ap, d))
        for c in range(3):
            residual[i + c] = avg[c] - next_q[c]
            residual[h + c] = diff[c] - orientation * next_d[c]
            jac[i + c][i : i + 3] = a[c][:3]
            jac[i + c][h : h + 3] = flip.scale(squared, b[c][:3])
            jac[h + c][i : i + 3] = b[c][:3]
            jac[h + c][h : h + 3] = a[c][:3]
            jac[i + c][i + 3] = avg_t[c]
            jac[i + c][h + 3] = squared * diff_t[c]
            jac[h + c][i + 3] = diff_t[c]
            jac[h + c][h + 3] = avg_t[c]
            jac[i + c][k + c] = -ONE
            jac[h + c][next_difference + c] = -orientation
            jac[i + c][-1] = avg_g[c]
            jac[h + c][-1] = diff_g[c]
            parameter[i + c] = avg_p[c]
            parameter[h + c] = diff_p[c]
        residual[i + 3] = dot(guard, next_q)
        residual[h + 3] = dot(guard, next_d)
        jac[i + 3][k : k + 3] = guard[:3]
        jac[h + 3][next_difference : next_difference + 3] = guard[:3]
        jac[i + 3][-1] = dot(guard_delta, next_q)
        jac[h + 3][-1] = dot(guard_delta, next_d)
    residual[-1] = values[N] - ONE
    jac[-1][N] = ONE
    return residual, jac, parameter


def known_origin():
    shooting = json.loads(flip.INPUT.read_text())
    box, _, _, planar, _, _ = flip.certify_zero(shooting)
    (a, b), _ = planar
    vector = [ONE, ZERO, -(ONE + a) * b.reciprocal(), ZERO]
    difference = []
    matrices, _, surfaces = flip.dynamics(box[-1])
    for j, (_, _, surface) in enumerate(flip.SEGMENTS):
        i, k = 4 * j, (4 * j + 4) % N
        matrix = matrices[j]
        propagated = matvec(matrix_exp(matrix, box[i + 3]), vector)
        hit = box[k : k + 3] + [ONE]
        velocity = matvec(matrix, hit)
        guard = surfaces[surface][0]
        delta_time = -dot(guard, propagated) * dot(guard, velocity).reciprocal()
        difference += vector[:3] + [delta_time]
        vector = flip.add(propagated, flip.scale(delta_time, velocity))
    return box[:-1] + difference + [box[-1]]


def propose():
    import numpy as np

    values = flip.midpoints(known_origin())
    for _ in range(4):
        residual, jac, _ = system(values, ZERO)
        numeric = np.asarray(
            [[(x.lo + x.hi) / (2 * SCALE) for x in row] for row in jac]
        )
        inverse = [[point(float(x)) for x in row] for row in np.linalg.inv(numeric)]
        values = flip.midpoints(
            flip.add(values, flip.scale(-ONE, matvec(inverse, residual)))
        )
    return {
        "scale": SCALE,
        "center": [x.lo for x in values],
        "inverse": [[x.lo for x in row] for row in inverse],
    }


def add_model_tail(matrix, bound):
    return [
        [
            cont.Model(x.a, x.coefficients, x.error + Interval(-bound, bound))
            for x in row
        ]
        for row in matrix
    ]


def model_even_and_odd(matrix, difference_time, squared):
    generator = [[x * difference_time for x in row] for row in matrix]
    squared_generator = cont.matmul(generator, generator)
    kernel = [[x * squared for x in row] for row in squared_generator]
    norm = Q(max(sum(x.hull().abs_bound() for x in row) for row in kernel), SCALE)
    if norm > Q(1, 2):
        raise ArithmeticError("amplitude square exceeds the Taylor model series bound")
    orders = 10
    even_term = odd_term = [[cont.Model(x) for x in row] for row in identity(4)]
    even = odd = even_term
    for j in range(1, orders + 1):
        e = point(Q(1, 2 * j * (2 * j - 1)))
        o = point(Q(1, 2 * j * (2 * j + 1)))
        even_term = [
            [x.scale(e) for x in row] for row in cont.matmul(kernel, even_term)
        ]
        odd_term = [[x.scale(o) for x in row] for row in cont.matmul(kernel, odd_term)]
        even = matrix_add(even, even_term)
        odd = matrix_add(odd, odd_term)
    omitted = orders + 1
    e = point(2 * norm**omitted / factorial(2 * omitted)).hi
    o = point(2 * norm**omitted / factorial(2 * omitted + 1)).hi
    return add_model_tail(even, e), cont.matmul(generator, add_model_tail(odd, o))


def prediction_residual(center, tangent, squared):
    half = Interval(squared.hi, squared.hi).div_nat(2)
    parameter = cont.Model(half, (half, ZERO, ZERO, ZERO))
    state = [
        cont.Model(x + half * y, (half * y, ZERO, ZERO, ZERO))
        for x, y in zip(center, tangent, strict=True)
    ]
    gain = state[-1]
    result = [cont.MZERO] * SIZE
    guards_zero, guards_one = orbit.guard_rows(Q(0)), orbit.guard_rows(Q(1))
    for j, (diode, active, surface) in enumerate(orbit.SEGMENTS):
        i, k = 4 * j, (4 * j + 4) % N
        h, next_difference = N + i, N + k
        matrix = [
            cont.parameterized(a, b, gain)
            for a, b in zip(
                orbit.field(diode, active, Q(0)),
                orbit.field(diode, active, Q(1)),
                strict=True,
            )
        ]
        guard = cont.parameterized(guards_zero[surface], guards_one[surface], gain)
        q = state[i : i + 3] + [cont.MONE]
        d = state[h : h + 3] + [cont.MZERO]
        next_q = state[k : k + 3] + [cont.MONE]
        next_d = state[next_difference : next_difference + 3] + [cont.MZERO]
        even, odd = model_even_and_odd(matrix, state[h + 3], parameter)
        flow = cont.flow(matrix, state[i + 3])
        a, b = cont.matmul(flow, even), cont.matmul(flow, odd)
        even_q, odd_d = cont.matvec(a, q), cont.matvec(b, d)
        odd_q, even_d = cont.matvec(b, q), cont.matvec(a, d)
        for c in range(3):
            result[i + c] = even_q[c] + parameter * odd_d[c] - next_q[c]
            result[h + c] = (
                odd_q[c] + even_d[c] + next_d[c]
                if k == 0
                else odd_q[c] + even_d[c] - next_d[c]
            )
        result[i + 3] = cont.dot(guard, next_q)
        result[h + 3] = cont.dot(guard, next_d)
    result[-1] = state[N] - cont.MONE
    return result


def verify_tube(data, bits):
    def point_value(n):
        return Interval(n, n)

    center_raw, inverse_raw = data["center"], data["inverse"]
    if (
        data["scale"] != SCALE
        or len(center_raw) != SIZE
        or len(inverse_raw) != SIZE
        or any(len(row) != SIZE for row in inverse_raw)
        or any(type(x) is not int for x in center_raw)
        or any(type(x) is not int for row in inverse_raw for x in row)
    ):
        raise ValueError("invalid doubled-branch shooting data")
    center = list(map(point_value, center_raw))
    inverse = [list(map(point_value, row)) for row in inverse_raw]
    squared = Interval(0, SCALE // 2**bits)
    _, jac, partial = system(center, ZERO)
    tangent = flip.midpoints(flip.solve_linear(inverse, jac, [-x for x in partial]))
    prediction = flip.add(center, flip.scale(squared, tangent))
    residual_model = list(enumerate(prediction_residual(center, tangent, squared)))
    defect = max(
        cont.left_multiply(row, residual_model).hull().abs_bound() for row in inverse
    )
    radius = 3 * max(defect, RADIUS_FLOOR)
    enclosure = flip.add(prediction, [Interval(-radius, radius)] * SIZE)
    _, jac, partial = system(enclosure, squared)
    contraction = flip.identity_error(inverse, jac)
    if defect * SCALE + contraction * radius >= radius * SCALE:
        raise ArithmeticError(
            f"tube contraction failed at 2^-{bits}: "
            f"radius {radius / SCALE:g}, norm {contraction / SCALE:g}"
        )
    if flip.row_norm(flip.add(known_origin(), flip.scale(-ONE, center))) > radius:
        raise ArithmeticError("critical branch at zero amplitude not enclosed")
    slope = flip.solve_linear(inverse, jac, [-x for x in partial])[-1]
    if slope.lo <= 0:
        raise ArithmeticError(f"gain derivative sign not proved: {flip.bounds(slope)}")
    return enclosure, squared, slope, radius, contraction, center, tangent


def sqrt_interval(raw):
    value = isqrt(raw * SCALE)
    return Interval(value, value if value * value == raw * SCALE else value + 1)


def reciprocal_model(value):
    center = flip.midpoints([value.a])[0].reciprocal()
    change = value.scale(center) - cont.MONE
    bound = change.hull().abs_bound()
    if bound >= SCALE:
        raise ArithmeticError("reciprocal Taylor model does not contract")
    total = term = cont.MONE
    for _ in range(cont.DEGREE):
        term = term * (-change)
        total += term
    norm = Q(bound, SCALE)
    tail = point(norm ** (cont.DEGREE + 1) / (1 - norm)).hi
    return cont.Model(
        total.a, total.coefficients, total.error + Interval(-tail, tail)
    ).scale(center)


def trace_bound(center, tangent, squared, radius):
    maximum = Interval(squared.hi, squared.hi)
    a_max = sqrt_interval(maximum.hi)
    amplitude = cont.Model(ZERO, (a_max, ZERO, ZERO, ZERO))
    state = [
        cont.Model(x, (ZERO, maximum * y, ZERO, ZERO), Interval(-radius, radius))
        for x, y in zip(center, tangent, strict=True)
    ]
    average = state[:N]
    difference = [amplitude * x for x in state[N : 2 * N]]
    gain = state[-1]
    plus = [x + y for x, y in zip(average, difference, strict=True)]
    minus = [x - y for x, y in zip(average, difference, strict=True)]
    both = plus + minus
    product = [[cont.Model(x) for x in row] for row in identity(3)]
    rows_0 = orbit.guard_rows(Q(0))
    rows_1 = orbit.guard_rows(Q(1))
    for j, (diode, active, surface) in enumerate(orbit.SEGMENTS * 2):
        i, k = 4 * j, (4 * j + 4) % (2 * N)
        matrix = [
            cont.parameterized(a, b, gain)
            for a, b in zip(
                orbit.field(diode, active, Q(0)),
                orbit.field(diode, active, Q(1)),
                strict=True,
            )
        ]
        terminal = both[k : k + 3] + [cont.MONE]
        normal = cont.parameterized(rows_0[surface], rows_1[surface], gain)[:3]
        velocity = cont.matvec(matrix, terminal)[:3]
        inverse = reciprocal_model(cont.dot(normal, velocity))
        projection = [
            [
                cont.Model(entry) - v * n * inverse
                for entry, n in zip(row, normal, strict=True)
            ]
            for row, v in zip(identity(3), velocity, strict=True)
        ]
        transition = cont.flow(matrix, both[i + 3])
        product = cont.matmul(
            cont.matmul(projection, [row[:3] for row in transition[:3]]), product
        )
    return (product[0][0] + product[2][2]).hull()


def check_cycles(box, squared):
    gain = box[-1]
    amplitude = Interval(0, sqrt_interval(squared.hi).hi)
    mean = box[:N]
    difference = flip.scale(amplitude, box[N : 2 * N])
    plus = flip.add(mean, difference)
    minus = flip.add(mean, flip.scale(-ONE, difference))
    boundary = point(orbit.BOUNDARY)
    margin = min((plus[2] - boundary).lo, (minus[2] - boundary).lo)
    if margin <= 0:
        raise ArithmeticError("the two section points must lie inside the safe set")
    flows, _, surfaces = flip.dynamics(gain)
    guards = {name: row for name, (row, _) in surfaces.items()}
    cells, _ = orbit.check_guard_enclosures(
        plus + minus, flows * 2, guards, orbit.SEGMENTS * 2, filter_concavity=True
    )
    entry = 4 * next(i for i, (_, active, _) in enumerate(orbit.SEGMENTS) if active)
    if all(x.lo <= 0 <= x.hi for x in box[N + entry : N + entry + 3]):
        raise ArithmeticError(
            "distinct filter entries not proved for positive amplitude"
        )
    # The determinant for a continuous piecewise-affine flow on return
    # to the same point is exp(integral divergence); event flux cancels.
    divergence = ZERO
    for j, matrix in enumerate(flows * 2):
        diagonal = sum((matrix[k][k] for k in range(3)), ZERO)
        divergence += diagonal * (plus + minus)[4 * j + 3]
    return sum(cells), divergence, margin


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--propose", action="store_true")
    parser.add_argument("--bits", type=int, default=33)
    args = parser.parse_args()
    if not 1 <= args.bits <= 100:
        parser.error("--bits must be between 1 and 100")
    data = propose() if args.propose else json.loads(DATA.read_text())
    box, squared, slope, radius, contraction, center, tangent = verify_tube(
        data, args.bits
    )
    cells, divergence, margin = check_cycles(box, squared)
    trace = trace_bound(center, tangent, squared, radius)
    if trace.lo <= -SCALE or divergence.hi >= 0:
        raise ArithmeticError(
            f"stability exclusion failed: trace={flip.bounds(trace)}, "
            f"divergence={flip.bounds(divergence)}"
        )
    if args.propose:
        DATA.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(
        json.dumps(
            {
                "squared_amplitude_upper": f"2^-{args.bits}",
                "gain_derivative": flip.bounds(slope),
                "gain_span_lower": orbit.decimal_bound(
                    (slope * Interval(squared.hi, squared.hi)).lo, False
                ),
                "trace": flip.bounds(trace),
                "integral_divergence": flip.bounds(divergence),
                "contraction_upper": orbit.upper(contraction),
                "correction_radius_upper": orbit.upper(radius),
                "guard_cover_cells": cells,
                "section_safety_margin_lower": orbit.decimal_bound(margin, False),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

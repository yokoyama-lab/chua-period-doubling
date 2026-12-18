#!/usr/bin/env python3
"""Certify a nondegenerate flip for Figure 6 using dyadic intervals."""

import argparse
import json
from fractions import Fraction as Q

import certify_orbit as orbit
from dyadic import (ONE, SCALE, ZERO, Interval, ceildiv, dot, identity,
                    inf_norm, matmul, matrix_exp, matvec, point)


INPUT = orbit.OUTPUT / "flip_data.json"
SEGMENTS = orbit.SEGMENTS
N = 4 * len(SEGMENTS)
RADIUS_BITS = 128


def add(a, b):
    return [x + y for x, y in zip(a, b, strict=True)]


def scale(factor, a):
    return [factor * x for x in a]


def row_norm(a):
    return max(x.abs_bound() for x in a)


def parameterized(make, gain):
    base, at_one = make(Q(0)), make(Q(1))
    gradient = [point(y - x) for x, y in zip(base, at_one, strict=True)]
    return add([point(x) for x in base], scale(gain, gradient)), gradient


def dynamics(gain, *, boundary=None):
    matrices, slopes = [], []
    for diode, active, _ in SEGMENTS:
        rows = [parameterized(lambda k: orbit.field(diode, active, k)[i], gain)
                for i in range(4)]
        matrices.append([value for value, _ in rows])
        slopes.append([slope for _, slope in rows])
    surfaces = {name: parameterized(lambda k: orbit.guard_rows(k)[name], gain)
                for name in orbit.guard_rows(Q(0))}
    if boundary is not None:
        offset = gain * boundary
        for j, (_, active, _) in enumerate(SEGMENTS):
            if active:
                matrices[j][2][3] = offset
                slopes[j][2][3] = boundary
        surfaces["filter"][0][3] = offset
        surfaces["filter"][1][3] = boundary
    return matrices, slopes, surfaces


def boundary_dynamics(gain, boundary):
    """Values and boundary derivatives at fixed gain."""
    matrices, _, surfaces = dynamics(gain, boundary=boundary)
    slopes = [[[ZERO] * 4 for _ in range(4)] for _ in SEGMENTS]
    for j, (_, active, _) in enumerate(SEGMENTS):
        if active:
            slopes[j][2][3] = gain
    rows = {name: (row, [ZERO] * 4) for name, (row, _) in surfaces.items()}
    rows["filter"][1][3] = gain
    return matrices, slopes, rows


def upper3(a):
    return [row[:3] for row in a[:3]]


def flow_parameter_derivative(a, slope, duration):
    if all(x == ZERO for row in slope for x in row):
        return [[ZERO] * 4 for _ in range(4)]
    block = [left + right for left, right in zip(a, slope, strict=True)]
    block += [[ZERO] * 4 + row for row in a]
    exponent = matrix_exp(block, duration)
    return [row[4:] for row in exponent[:4]]


def switch_matrix(at_end, a, flow, normal):
    velocity = matvec(a, at_end)[:3]
    inverse = dot(normal, velocity).reciprocal()
    projection = [add(row, scale(-v * inverse, normal))
                  for row, v in zip(identity(3), velocity, strict=True)]
    return projection, velocity, inverse, matmul(projection, upper3(flow))


def differentiate_switch(projection, velocity, inverse, normal, flow,
                         velocity_delta, normal_delta, flow_delta):
    denominator_delta = dot(normal, velocity_delta) + dot(normal_delta, velocity)
    projection_delta = []
    for v, dv in zip(velocity, velocity_delta, strict=True):
        projection_delta.append(add(
            scale(-inverse * dv + v * inverse * inverse * denominator_delta, normal),
            scale(-inverse * v, normal_delta),
        ))
    return [add(x, y) for x, y in zip(matmul(projection_delta, upper3(flow)),
                                    matmul(projection, upper3(flow_delta)), strict=True)]


def flip_system(values, *, include_return=True, fixed_gain=None, boundary=None):
    """Shooting equations and the flip condition, with their interval Jacobian.

    The final derivative column is with respect to the gain by default.
    Pass boundary to evaluate that Jacobian at a different fixed boundary.
    With fixed_gain, the final input and derivative column are the boundary.
    """
    if fixed_gain is not None and boundary is not None:
        raise ValueError("specify either a fixed gain or a fixed boundary")
    matrices, slopes, surfaces = (
        dynamics(values[-1], boundary=boundary)
        if fixed_gain is None else boundary_dynamics(fixed_gain, values[-1])
    )
    residual = [ZERO] * (N + 1)
    jac = [[ZERO] * (N + 1) for _ in range(N + 1)]
    parts, variations = [], []
    for j, (_, _, surface) in enumerate(SEGMENTS):
        i, k = 4*j, (4*j + 4) % N
        start = values[i:i+3] + [ONE]
        end = values[k:k+3] + [ONE]
        time = values[i+3]
        matrix, slope = matrices[j], slopes[j]
        guard, guard_delta = surfaces[surface]
        flow = matrix_exp(matrix, time)
        flow_delta = flow_parameter_derivative(matrix, slope, time)
        flow_time = matmul(matrix, flow)
        residual[i:i+3] = add(matvec(flow, start), scale(-ONE, end))[:3]
        time_derivative = matvec(flow_time, start)
        parameter_derivative = matvec(flow_delta, start)
        for c in range(3):
            jac[i+c][i:i+3] = flow[c][:3]
            jac[i+c][i+3] = time_derivative[c]
            jac[i+c][k+c] = -ONE
            jac[i+c][-1] = parameter_derivative[c]
        residual[i+3] = dot(guard, end)
        jac[i+3][k:k+3] = guard[:3]
        jac[i+3][-1] = dot(guard_delta, end)
        if not include_return:
            continue
        normal = guard[:3]
        projection, velocity, inverse, part = switch_matrix(end, matrix, flow, normal)
        parts.append(part)
        changes = [(k+c, [row[c] for row in matrix[:3]], [ZERO]*3, [[ZERO]*4]*4)
                   for c in range(3)]
        changes += [(i+3, [ZERO]*3, [ZERO]*3, flow_time),
                    (N, matvec(slope, end)[:3], guard_delta[:3], flow_delta)]
        variations.append([
            (index, differentiate_switch(projection, velocity, inverse, normal, flow,
                                         dv, dn, de))
            for index, dv, dn, de in changes
        ])
    if not include_return:
        return residual[:N], jac[:N], None
    prefixes = [identity(3)]
    for part in parts:
        prefixes.append(matmul(part, prefixes[-1]))
    suffixes = [identity(3)]
    for part in reversed(parts):
        suffixes.append(matmul(suffixes[-1], part))
    planar = [[prefixes[-1][i][j] for j in (0, 2)] for i in (0, 2)]
    (a, b), (c, d) = planar
    residual[-1] = (ONE+a)*(ONE+d) - b*c
    for j, changes in enumerate(variations):
        for index, delta in changes:
            derivative = matmul(matmul(suffixes[-2-j], delta), prefixes[j])
            jac[-1][index] = (jac[-1][index] + (ONE+d)*derivative[0][0]
                              + (ONE+a)*derivative[2][2] - c*derivative[0][2]
                              - b*derivative[2][0])
    return residual, jac, planar


def midpoints(vector):
    centers = [(x.lo + x.hi) // 2 for x in vector]
    return [Interval(center, center) for center in centers]


def identity_error(preconditioner, jac):
    product = matmul(preconditioner, jac)
    return inf_norm([add(a, scale(-ONE, b))
                     for a, b in zip(identity(len(jac)), product, strict=True)])


def propose():
    import numpy as np
    from scipy.optimize import brentq

    from gain_pilot import multiplier_plus_one, shooting_root

    saved = json.loads(orbit.INPUT.read_text())
    base = np.asarray(saved["center"], dtype=float)/float(saved["scale"])
    gain = brentq(lambda k: multiplier_plus_one(k, base), 15.2, 15.3, xtol=1e-13)
    initial, _ = shooting_root(Q(gain), base)
    center = [point(float(v)) for v in np.append(initial, gain)]
    for _ in range(5):
        residual, jac, _ = flip_system(center)
        approx_jac = np.array([[(x.lo + x.hi)/(2*SCALE) for x in row] for row in jac])
        inverse = np.linalg.inv(approx_jac)
        preconditioner = [[point(float(value)) for value in row] for row in inverse]
        center = midpoints(add(center, scale(-ONE, matvec(preconditioner, residual))))
    return {"scale": SCALE, "center": [x.lo for x in center],
            "preconditioner": [[x.lo for x in row] for row in preconditioner]}


def certify_zero(data):
    size = N+1
    center_raw, inverse_raw = data["center"], data["preconditioner"]
    if (data["scale"] != SCALE or len(center_raw) != size or len(inverse_raw) != size
        or any(len(row) != size for row in inverse_raw)
        or any(type(x) is not int for x in center_raw)
        or any(type(x) is not int for row in inverse_raw for x in row)):
        raise ValueError("unexpected dyadic critical-point data")
    center = [Interval(x, x) for x in center_raw]
    inverse = [[Interval(x, x) for x in row] for row in inverse_raw]
    radius = SCALE // 2**RADIUS_BITS
    box = add(center, [Interval(-radius, radius)]*size)
    residual, _, _ = flip_system(center)
    _, jac, planar = flip_system(box)
    defect = row_norm(matvec(inverse, residual))
    error = identity_error(inverse, jac)
    if defect*SCALE + error*radius >= radius*SCALE:
        raise ArithmeticError("critical-point contraction failed")
    return box, inverse, jac, planar, defect, error


def primary_preconditioner(inverse):
    # Remove the last row and column by a Schur complement of the
    # inverse of the augmented Jacobian. The result is a candidate.
    inv_bottom = inverse[-1][-1].reciprocal()
    return [midpoints(add(row[:N], scale(-row[-1]*inv_bottom, inverse[-1][:N])))
            for row in inverse[:N]]


def crossing_speed(inverse, jac, other):
    """Implicit derivative of det(I+DP) along the local primary branch."""
    base_jac = [row[:N] for row in jac[:N]]
    rhs = [-row[-1] for row in jac[:N]]
    slope = solve_linear(primary_preconditioner(inverse), base_jac, rhs)
    det_slope = jac[-1][-1] + dot(jac[-1][:N], slope)
    return det_slope*(ONE+other).reciprocal()


def solve_linear(approx, jac, rhs):
    """Enclose solutions of all point systems in the supplied intervals."""
    error = identity_error(approx, jac)
    if error >= SCALE:
        raise ArithmeticError("failed to invert the interval Jacobian")
    center = midpoints(matvec(approx, rhs))
    residual = add(rhs, scale(-ONE, matvec(jac, center)))
    radius = ceildiv(SCALE*row_norm(matvec(approx, residual)), SCALE-error)
    return add(center, [Interval(-radius, radius)]*len(jac))


def direction_jet(box, matrices, surfaces, direction):
    """Coefficients of degree 1, 2, 3 of the return on a line in y=0."""
    a1 = [direction[0], ZERO, direction[1], ZERO]
    a2, a3 = [ZERO]*4, [ZERO]*4
    for j, (matrix, (_, _, surface)) in enumerate(zip(matrices, SEGMENTS, strict=True)):
        i, k = 4*j, (4*j+4) % N
        state = box[k:k+3] + [ONE]
        row = surfaces[surface][0]
        flow = matrix_exp(matrix, box[i+3])
        v = matvec(matrix, state)
        av = matvec(matrix, v)
        aav = matvec(matrix, av)
        inverse = dot(row, v).reciprocal()
        e1, e2, e3 = [matvec(flow, a) for a in (a1, a2, a3)]
        ae1 = matvec(matrix, e1)
        t1 = -dot(row, e1)*inverse
        t11 = t1*t1
        provisional2 = add(e2, add(scale(t1, ae1), scale(t11.div_nat(2), av)))
        t2 = -dot(row, provisional2)*inverse
        provisional3 = e3
        for increment in (
            scale(t1, matvec(matrix, e2)), scale(t2, ae1),
            scale(t11.div_nat(2), matvec(matrix, ae1)),
            scale(t1*t2, av), scale((t11*t1).div_nat(6), aav),
        ):
            provisional3 = add(provisional3, increment)
        t3 = -dot(row, provisional3)*inverse
        a1, a2, a3 = (add(e1, scale(t1, v)), add(provisional2, scale(t2, v)),
                      add(provisional3, scale(t3, v)))
    return [[a[0], a[2]] for a in (a1, a2, a3)]


def cubic_normal_form(box, planar, matrices, surfaces):
    (a, b), (c, d) = planar
    # Any nonzero row of DP+I gives a right null vector, any nonzero column
    # gives a left one. Unit length is unnecessary for the coefficient sign.
    v = max(([b, -(ONE+a)], [ONE+d, -c]), key=row_norm)
    w = max(([c, -(ONE+a)], [ONE+d, -b]), key=row_norm)
    w = scale(dot(w, v).reciprocal(), w)
    _, quadratic, cubic = direction_jet(box, matrices, surfaces, v)
    bb = scale(point(2), quadratic)
    inverse = ((ONE-a)*(ONE-d)-b*c).reciprocal()
    h = scale(inverse, matvec([[ONE-d, b], [c, ONE-a]], bb))
    mixed_plus = direction_jet(box, matrices, surfaces, add(v, h))[1]
    mixed_minus = direction_jet(box, matrices, surfaces, add(v, scale(-ONE, h)))[1]
    mixed = scale(point(Q(1, 2)), add(mixed_plus, scale(-ONE, mixed_minus)))
    value = dot(w, add(scale(point(-2), cubic), scale(-ONE, mixed)))
    return value, value * dot(v, v).reciprocal()


def bounds(x):
    return [orbit.decimal_bound(x.lo, False), orbit.upper(x.hi)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--propose", action="store_true")
    args = parser.parse_args()
    data = propose() if args.propose else json.loads(INPUT.read_text())
    box, inverse, jac, planar, defect, error = certify_zero(data)
    other = ONE + planar[0][0] + planar[1][1]
    if other.abs_bound() >= SCALE:
        raise ArithmeticError("second multiplier not proved inside the unit disk")
    matrices, _, surfaces = dynamics(box[-1])
    covers, _ = orbit.check_guard_enclosures(box[:-1], matrices,
                                             {name: row for name, (row, _) in surfaces.items()})
    activations = orbit.check_itinerary(SEGMENTS)
    if activations != 1:
        raise ArithmeticError("minimal period check requires one filter activation")
    initial_margin = box[2] - point(orbit.BOUNDARY)
    if initial_margin.lo <= 0:
        raise ArithmeticError("the critical orbit's section point must be inside the safe set")
    slope = crossing_speed(inverse, jac, other)
    cubic, normalized_cubic = cubic_normal_form(box, planar, matrices, surfaces)
    if slope.hi >= 0 or cubic.hi >= 0:
        raise ArithmeticError(f"flip signs unproved: speed={bounds(slope)}, cubic={bounds(cubic)}")
    result = {
        "critical_gain": bounds(box[-1]),
        "period": bounds(sum(box[3:N:4], ZERO)),
        "other_multiplier": bounds(other),
        "critical_multiplier_slope": bounds(slope),
        "second_iterate_cubic_coefficient": bounds(cubic),
        "unit_eigenvector_cubic_coefficient": bounds(normalized_cubic),
        "critical_shooting_radius": f"2^-{RADIUS_BITS}",
        "critical_shooting_defect_upper_dyadic_numerator": defect,
        "dyadic_denominator": SCALE,
        "critical_shooting_contraction_upper": orbit.upper(error),
        "filter_activations_per_period": activations,
        "initial_safety_margin": bounds(initial_margin),
        "guard_cover_cells": covers,
    }
    if args.propose:
        INPUT.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

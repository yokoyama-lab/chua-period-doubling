#!/usr/bin/env python3
"""Check the normalized flip coefficient by composing two event maps as jets."""

import json
from math import isqrt

import certify_flip as flip
from dyadic import Interval, ONE, SCALE, ZERO, dot, matvec, matrix_exp, point


def flow_jet(matrix, nominal, time):
    """Apply exp(M*time(e)) to nominal(e), modulo e**4."""
    total = nominal[:]
    term = nominal
    for order in range(1, 4):
        product = [matvec(matrix, vector) for vector in term]
        term = [[
            sum((time[j] * product[i-j][axis] for j in range(1, i+1)), ZERO).div_nat(order)
            for axis in range(4)
        ] for i in range(4)]
        total = [flip.add(a, b) for a, b in zip(total, term, strict=True)]
    return total


def event_maps(box):
    matrices, _, surfaces = flip.dynamics(box[-1])
    events = []
    for j, (matrix, (_, _, surface)) in enumerate(zip(matrices, flip.SEGMENTS, strict=True)):
        i = 4*j
        k = (i + 4) % flip.N
        end = box[k:k+3] + [ONE]
        guard = surfaces[surface][0]
        speed = dot(guard, matvec(matrix, end))
        events.append((matrix, matrix_exp(matrix, box[i+3]), end, guard, speed.reciprocal()))
    return events


def return_jet(events, initial):
    jet = [[coefficient[0], ZERO, coefficient[1], ZERO] for coefficient in initial]
    for matrix, flow, end, guard, inverse_speed in events:
        nominal = [end] + [matvec(flow, coefficient) for coefficient in jet]
        time = [ZERO] * 4
        for degree in range(1, 4):
            provisional = flow_jet(matrix, nominal, time)[degree]
            time[degree] = -dot(guard, provisional) * inverse_speed
        jet = flow_jet(matrix, nominal, time)[1:]
    return [[coefficient[0], coefficient[2]] for coefficient in jet]


def coefficient(box):
    events = event_maps(box)
    zero = [ZERO, ZERO]
    a, c = return_jet(events, [[ONE, ZERO], zero, zero])[0]
    b, d = return_jet(events, [[ZERO, ONE], zero, zero])[0]
    right = [b, -(ONE+a)]
    left = [c, -(ONE+a)]
    left = flip.scale(dot(left, right).reciprocal(), left)
    quadratic = return_jet(events, [right, zero, zero])[1]
    # (I - DP) times this coefficient equals the straight-line quadratic term.
    inverse = ((ONE-a)*(ONE-d) - b*c).reciprocal()
    curved = flip.scale(inverse, matvec([[ONE-d, b], [c, ONE-a]], quadratic))
    # P sends the first two coefficients (right, curved) to (-right, curved).
    # The cubic term from the first pass enters the second through DP alone;
    # after projecting onto the left eigenvector its contribution is negated.
    first = return_jet(events, [right, curved, zero])[2]
    second = return_jet(events, [flip.scale(-ONE, right), curved, zero])[2]
    projected = dot(left, [x-y for x, y in zip(second, first, strict=True)])
    return projected * dot(right, right).reciprocal()


def main():
    data = json.loads(flip.INPUT.read_text())
    box, inverse, jacobian, planar, _, _ = flip.certify_zero(data)
    matrices, _, surfaces = flip.dynamics(box[-1])
    _, primary = flip.cubic_normal_form(box, planar, matrices, surfaces)
    direct = coefficient(box)
    if min(primary.hi, direct.hi) < max(primary.lo, direct.lo):
        raise ArithmeticError("the two interval enclosures for the coefficient are disjoint")
    if primary.hi >= 0 or direct.hi >= 0:
        raise ArithmeticError("the coefficient sign was not proved by both methods")
    other = ONE + planar[0][0] + planar[1][1]
    speed = flip.crossing_speed(inverse, jacobian, other)
    squared = point(8) * speed * primary.reciprocal()
    if squared.lo <= 0:
        raise ArithmeticError("leading squared separation must be positive")
    lo = isqrt(squared.lo * SCALE)
    hi = isqrt(squared.hi * SCALE)
    if hi*hi < squared.hi * SCALE:
        hi += 1
    print(json.dumps({"normalized_formula": flip.bounds(primary),
                      "normalized_second_return": flip.bounds(direct),
                      "section_separation_sqrt_limit": flip.bounds(Interval(lo, hi))}, indent=2))


if __name__ == "__main__":
    main()

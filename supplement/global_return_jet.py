"""Enclose section-return jets through the open multiple-shooting equations."""

import certify_flip as flip
from continuation import Model, inverse_candidate
from dyadic import (
    Interval,
    ONE,
    SCALE,
    ZERO,
    ceildiv,
    dot,
    identity,
    matmul,
    matrix_exp,
    matvec,
    point,
)


def preconditioned_error(jacobian, approximate):
    product = matmul(approximate, jacobian)
    return [
        [(a - b).abs_bound() for a, b in zip(eye, row, strict=True)]
        for eye, row in zip(identity(len(jacobian)), product, strict=True)
    ]


def preconditioned_solver(jacobian, approximate, weights=None):
    """Enclose J x = rhs using a numerical inverse with a certified defect."""
    error = preconditioned_error(jacobian, approximate)
    if weights is None:
        weights = [SCALE] * len(jacobian)
    contraction = max(
        ceildiv(sum(a * w for a, w in zip(row, weights, strict=True)), weight)
        for row, weight in zip(error, weights, strict=True)
    )
    if contraction >= SCALE:
        raise ArithmeticError("interval Jacobian not proved invertible")

    def solve(rhs):
        center = flip.midpoints(matvec(approximate, rhs))
        residual = flip.add(rhs, flip.scale(-ONE, matvec(jacobian, center)))
        defect = [x.abs_bound() for x in matvec(approximate, residual)]
        normalized_defect = max(
            ceildiv(SCALE * d, w) for d, w in zip(defect, weights, strict=True)
        )
        radius = [ceildiv(w * normalized_defect, SCALE - contraction) for w in weights]
        # Refine the norm bound by iterating the componentwise inequality
        # |x-center| <= |R(rhs-J center)| + |I-RJ| |x-center|.
        for _ in range(8):
            radius = [
                min(
                    old,
                    d
                    + ceildiv(
                        sum(a * r for a, r in zip(row, radius, strict=True)), SCALE
                    ),
                )
                for old, d, row in zip(radius, defect, error, strict=True)
            ]
        return [x + Interval(-r, r) for x, r in zip(center, radius, strict=True)]

    return solve


def jets(box, matrices, surfaces):
    """Return a solver for power-series coefficients of the local section map."""

    n = flip.N
    flows, velocities, matrix_flows = [], [], []
    jacobian = [[ZERO] * n for _ in range(n)]
    for j, (matrix, (_, _, surface)) in enumerate(
        zip(matrices, flip.SEGMENTS, strict=True)
    ):
        i, k = 4 * j, (4 * j + 4) % n
        end_state = box[k : k + 3] + [ONE]
        flow = matrix_exp(matrix, box[i + 3])
        velocity = matvec(matrix, end_state)
        row = surfaces[surface][0]
        flows.append(flow)
        velocities.append(velocity)
        matrix_flows.append(matmul(matrix, flow))
        for coordinate in range(3):
            if i:
                jacobian[i + coordinate][i - 4 : i - 1] = flow[coordinate][:3]
            jacobian[i + coordinate][i + coordinate] = -ONE
            jacobian[i + coordinate][i + 3] = velocity[coordinate]
        jacobian[i + 3][i : i + 3] = row[:3]

    columns = [
        [(i, Model(entry)) for i, entry in enumerate(column) if entry != ZERO]
        for column in zip(*jacobian, strict=True)
    ]
    approximate = [flip.midpoints(row) for row in inverse_candidate(columns)]
    precondition = preconditioned_solver(jacobian, approximate)

    def solve(vectors):
        rhs = [
            entry
            for vector in vectors
            for entry in [-vector[0], -vector[1], -vector[2], ZERO]
        ]
        return precondition(rhs)

    def first(direction):
        start = [direction[0], ZERO, direction[1], ZERO]
        return start, solve([matvec(flows[0], start)] + [[ZERO] * 4] * (n // 4 - 1))

    def directions(start, coefficients):
        for i in range(0, n, 4):
            if i:
                start = coefficients[i - 4 : i - 1] + [ZERO]
            yield start, coefficients[i + 3]

    def second(start_and_first):
        start, linear = start_and_first
        terms = []
        for j, (start, t1) in enumerate(directions(start, linear)):
            ae1 = matvec(matrix_flows[j], start)
            av = matvec(matrices[j], velocities[j])
            terms.append(
                flip.add(flip.scale(t1, ae1), flip.scale((t1 * t1).div_nat(2), av))
            )
        return solve(terms)

    def third(start_and_first, quadratic):
        start, linear = start_and_first
        terms = []
        for j, ((u1, t1), (u2, t2)) in enumerate(
            zip(
                directions(start, linear),
                directions([ZERO] * 4, quadratic),
                strict=True,
            )
        ):
            m = matrices[j]
            ae1 = matvec(matrix_flows[j], u1)
            ae2 = matvec(matrix_flows[j], u2)
            av = matvec(m, velocities[j])
            terms.append(
                [
                    t1 * e2
                    + t2 * e1
                    + (t1 * t1).div_nat(2) * me1
                    + t1 * t2 * acceleration
                    + (t1 * t1 * t1).div_nat(6) * jerk
                    for e1, e2, me1, acceleration, jerk in zip(
                        ae1, ae2, matvec(m, ae1), av, matvec(m, av), strict=True
                    )
                ]
            )
        return solve(terms)

    def mixed(first_u, first_v):
        terms = []
        for j, ((u, tu), (v, tv)) in enumerate(
            zip(directions(*first_u), directions(*first_v), strict=True)
        ):
            terms.append(
                [
                    tu * ev + tv * eu + tu * tv * a
                    for eu, ev, a in zip(
                        matvec(matrix_flows[j], u),
                        matvec(matrix_flows[j], v),
                        matvec(matrices[j], velocities[j]),
                        strict=True,
                    )
                ]
            )
        return solve(terms)

    return first, second, third, mixed


def section(coefficients):
    return [coefficients[-4], coefficients[-2]]


def coefficient(box, matrices, surfaces):
    """Return the c coefficient in the unit eigenvector convention."""

    first, second, third, mixed = jets(box, matrices, surfaces)
    a, c = section(first([ONE, ZERO])[1])
    b, d = section(first([ZERO, ONE])[1])
    # Either nonzero row/column gives a right/left null vector of DP+I.
    v = max(([b, -(ONE + a)], [ONE + d, -c]), key=flip.row_norm)
    w = max(([c, -(ONE + a)], [ONE + d, -b]), key=flip.row_norm)
    w = flip.scale(dot(w, v).reciprocal(), w)
    linear = first(v)
    quadratic = second(linear)
    bb = flip.scale(point(2), section(quadratic))
    inverse = ((ONE - a) * (ONE - d) - b * c).reciprocal()
    h = flip.scale(inverse, matvec([[ONE - d, b], [c, ONE - a]], bb))
    cubic = section(third(linear, quadratic))
    bilinear = section(mixed(linear, first(h)))
    value = dot(w, flip.add(flip.scale(point(-2), cubic), flip.scale(-ONE, bilinear)))
    return value * dot(v, v).reciprocal()

#!/usr/bin/env python3
"""Check gain intervals of the primary branch around saved shooting solutions."""

import json
from fractions import Fraction as Q

import certify_flip as flip
import certify_orbit as orbit
from dyadic import Interval, ONE, SCALE, ceildiv, matvec, point


def jacobian_parts(jacobian):
    return [row[:-1] for row in jacobian], [row[-1] for row in jacobian]


def interval_tube(center, preconditioner, gain, offsets):
    """Check a graph q(gain), using a predictor linear in the gain."""
    residual, nominal_jac, _ = flip.flip_system(center + [gain], include_return=False)
    matrix, parameter = jacobian_parts(nominal_jac)
    tangent = flip.midpoints(flip.solve_linear(preconditioner, matrix,
                                              [-x for x in parameter]))
    prediction = flip.add(center, flip.scale(offsets, tangent))
    span = gain + offsets
    defect = flip.row_norm(matvec(preconditioner, residual))

    _, prediction_jac, _ = flip.flip_system(prediction + [span], include_return=False)
    matrix, parameter = jacobian_parts(prediction_jac)
    direction = flip.add(matvec(matrix, tangent), parameter)
    growth = flip.row_norm(matvec(preconditioner, direction))
    # Integrate the derivative of the error along the predictor, measuring
    # distance from its known error at the center of the gain interval.
    defect += ceildiv(growth * offsets.abs_bound(), SCALE)
    radius = 2 * max(defect, SCALE // 2**40)
    enclosure = flip.add(prediction, [Interval(-radius, radius)]*len(center))
    _, tube_jac, _ = flip.flip_system(enclosure + [span], include_return=False)
    matrix, _ = jacobian_parts(tube_jac)
    contraction = flip.identity_error(preconditioner, matrix)
    if defect*SCALE + contraction*radius >= radius*SCALE:
        raise ArithmeticError("uniform shooting contraction failed")
    matrices, _, surfaces = flip.dynamics(span)
    covers, _ = orbit.check_guard_enclosures(
        enclosure, matrices, {name: row for name, (row, _) in surfaces.items()})
    return tangent, radius, contraction, sum(covers)


def anchor_from_data(data):
    return ([point(Q(x, data["scale"])) for x in data["center"]],
            [[point(Q(x, data["scale"])) for x in row] for row in data["preconditioner"]])


def included(inner, outer):
    return all(y.lo <= x.lo and x.hi <= y.hi for x, y in zip(inner, outer, strict=True))


def prove(gain, center, inverse, reference, offsets, label):
    tangent, radius, contraction, cells = interval_tube(center, inverse, gain, offsets)
    anchor_gain = reference[-1]
    anchor_prediction = flip.add(center, flip.scale(anchor_gain-gain, tangent))
    separation = flip.add(reference[:-1], flip.scale(-ONE, anchor_prediction))
    if flip.row_norm(separation) > radius:
        raise ArithmeticError("known orbit not enclosed inside the parameterized shooting ball")
    if not included([anchor_gain], [gain+offsets]):
        raise ArithmeticError("known gain not enclosed inside the gain interval")
    # Report an inner decimal interval. An outward decimal conversion
    # here could advertise gain values outside the validated domain.
    span = gain + offsets
    return {"anchor": label,
            "gain_interval": [orbit.upper(span.lo), orbit.decimal_bound(span.hi, False)],
            "correction_radius_upper": orbit.upper(radius),
            "contraction_upper": orbit.upper(contraction),
            "guard_cover_cells": cells}


def main():
    baseline = json.loads(orbit.INPUT.read_text())
    baseline_center, baseline_inverse = anchor_from_data(baseline)
    baseline_box, *_ = orbit.check_shooting(baseline)
    critical = json.loads(flip.INPUT.read_text())
    critical_box, inverse, *_ = flip.certify_zero(critical)
    critical_center = flip.midpoints(critical_box)
    result = []
    for gain, center, preconditioner, reference, half_width, label in (
        (point(15), baseline_center, baseline_inverse, baseline_box+[point(15)],
         Q(1, 500000), "Figure 6"),
        (critical_center[-1], critical_center[:-1], flip.primary_preconditioner(inverse),
         critical_box, Q(1, 100000), "critical orbit"),
    ):
        # Round the radius down so its negation and positive value are exact.
        radius = point(half_width).lo
        result.append(prove(gain, center, preconditioner, reference,
                            Interval(-radius, radius), label))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

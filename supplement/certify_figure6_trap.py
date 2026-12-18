#!/usr/bin/env python3
"""Prove an explicit Figure 6 section trap using open multiple shooting."""

import argparse
import json

import certify_orbit as orbit
from dyadic import (
    ONE, SCALE, ZERO, Interval, ceildiv, identity, inf_norm, matmul, matrix_exp,
    matvec, point,
)


SIZE = 4 * len(orbit.SEGMENTS)
PIN_ROWS = ((SIZE - 4, 0), (SIZE - 2, 2))


def impose_section_input(residual, jacobian, states, section):
    """Pin the initial x,z in place of their last continuity equations."""
    for (row, axis), coordinate in zip(PIN_ROWS, section, strict=True):
        residual[row] = states[axis] - coordinate
        jacobian[row] = [ZERO] * SIZE
        jacobian[row][axis] = ONE
    # The last y continuity equation and the y=0 guard imply terminal y=0.


def open_preconditioner(closed_inverse, closed_jacobian):
    """Propose an inverse after the rank-two change to the closed equations."""
    differences = []
    for row, axis in PIN_ROWS:
        difference = [-entry for entry in closed_jacobian[row]]
        difference[axis] += ONE
        differences.append(difference)
    columns = [[row[index] for index, _ in PIN_ROWS] for row in closed_inverse]
    (a, b), (c, d) = matmul(differences, columns)
    a += ONE
    d += ONE
    reciprocal = (a*d - b*c).reciprocal()
    small_inverse = [[d*reciprocal, -b*reciprocal], [-c*reciprocal, a*reciprocal]]
    correction = matmul(matmul(columns, small_inverse), matmul(differences, closed_inverse))
    inverse = []
    for old, update in zip(closed_inverse, correction, strict=True):
        row = []
        for old_entry, updated_entry in zip(old, update, strict=True):
            difference = old_entry - updated_entry
            midpoint = (difference.lo + difference.hi) // 2
            row.append(Interval(midpoint, midpoint))
        inverse.append(row)
    return inverse


def section(return_radius_bits):
    data = json.loads(orbit.INPUT.read_text())
    _, _, defect, contraction = orbit.check_shooting(data)
    fixed_error = ceildiv(defect * SCALE, SCALE - contraction)
    unit = SCALE // data["scale"]
    center = [Interval(value*unit, value*unit) for value in data["center"]]
    closed_inverse = [
        [Interval(value*unit, value*unit) for value in row] for row in data["preconditioner"]
    ]
    residual, jacobian = orbit.enclosure(center, orbit.DEFAULT_GAIN, orbit.SEGMENTS)
    inverse = open_preconditioner(closed_inverse, jacobian)
    radius = SCALE >> return_radius_bits
    parameters = [center[axis] + Interval(-radius, radius) for axis in (0, 2)]
    impose_section_input(residual, jacobian, center, parameters)
    radii = [
        2 * radius * (1 + ceildiv(sum(row[index].abs_bound() for index, _ in PIN_ROWS), SCALE))
        for row in inverse
    ]
    box = [value + Interval(-r, r) for value, r in zip(center, radii, strict=True)]
    box_residual, box_jacobian = orbit.enclosure(box, orbit.DEFAULT_GAIN, orbit.SEGMENTS)
    impose_section_input(box_residual, box_jacobian, box, parameters)
    preconditioned = matmul(inverse, box_jacobian)
    defect_bound = max(
        ceildiv(SCALE * entry.abs_bound(), r)
        for entry, r in zip(matvec(inverse, residual), radii, strict=True)
    )
    derivative_bound = max(
        ceildiv(
            sum((target - entry).abs_bound() * r
                for target, entry, r in zip(row, product, radii, strict=True)),
            own_radius,
        )
        for row, product, own_radius in zip(identity(SIZE), preconditioned, radii, strict=True)
    )
    if defect_bound + derivative_bound >= SCALE:
        raise ArithmeticError(
            f"open shooting inclusion failed at radius 2^-{return_radius_bits}, "
            f"defect {orbit.upper(defect_bound)}, contraction {orbit.upper(derivative_bound)}"
        )
    matrices = [
        [[point(entry) for entry in row] for row in orbit.field(diode, active)]
        for diode, active, _ in orbit.SEGMENTS
    ]
    rows = {
        name: [point(entry) for entry in row]
        for name, row in orbit.guard_rows(orbit.DEFAULT_GAIN).items()
    }
    endpoint = matvec(
        matrix_exp(matrices[-1], box[-1]), box[-4:-1] + [ONE],
    )
    endpoint[1] = ZERO
    cover, maps = orbit.check_guard_enclosures(
        box, matrices, rows, filter_concavity=True, terminal_state=endpoint,
    )
    planar = orbit.return_derivative(maps)
    one_return_norm = max(SCALE, inf_norm(planar))
    triple = matmul(planar, matmul(planar, planar))
    triple_return_norm = inf_norm(triple)
    if triple_return_norm >= SCALE:
        raise ArithmeticError(
            f"three-return contraction failed at radius 2^-{return_radius_bits}: "
            f"{orbit.upper(triple_return_norm)}"
        )
    # Bound both intermediate iterates by their distance to the exact fixed point.
    room = ((radius - fixed_error) * SCALE**2 // one_return_norm**2) - fixed_error
    if room <= 0:
        raise ArithmeticError("no room for intermediate returns")
    trap_radius = 1 << (room.bit_length() - 1)
    inclusion = fixed_error + ceildiv(triple_return_norm * (trap_radius + fixed_error), SCALE)
    if inclusion >= trap_radius:
        raise ArithmeticError("the triple return did not map the section square to its interior")
    trap_center = [center[0].lo, 0, center[2].lo]
    return {
        "status": "verified",
        "gain": str(orbit.DEFAULT_GAIN),
        "safety_boundary": str(orbit.BOUNDARY),
        "section_center_scaled": trap_center,
        "scale": SCALE,
        "open_section_radius_scale": radius,
        "trap_radius_scale": trap_radius,
        "fixed_point_center_error_upper": orbit.upper(fixed_error),
        "open_shooting_defect_upper": orbit.upper(defect_bound),
        "open_shooting_contraction_upper": orbit.upper(derivative_bound),
        "guard_cover_cells": cover,
        "return_derivative_norm_upper": orbit.upper(one_return_norm),
        "triple_return_derivative_norm_upper": orbit.upper(triple_return_norm),
        "triple_return_image_radius_upper": orbit.upper(inclusion),
        "triple_return_image_radius_scale_upper": inclusion,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--return-radius-bits", type=int, default=28)
    args = parser.parse_args()
    if not 0 < args.return_radius_bits < SCALE.bit_length() - 1:
        parser.error("return radius bits must lie strictly between 0 and the dyadic precision")
    print(json.dumps(section(args.return_radius_bits), indent=2))


if __name__ == "__main__":
    main()

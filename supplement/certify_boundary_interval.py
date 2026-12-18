#!/usr/bin/env python3
"""Certify a supercritical flip curve over a closed safety-boundary interval."""

import argparse
import json
from fractions import Fraction as Q

import certify_flip as flip
from global_return_jet import coefficient, preconditioned_error, preconditioned_solver
from dyadic import Interval, ONE, SCALE, ceildiv, matvec, point


def boundary_partial(orbit_box, boundary):
    _, jacobian, _ = flip.flip_system(
        orbit_box[:-1] + [boundary], fixed_gain=orbit_box[-1]
    )
    return [row[-1] for row in jacobian]


def contract_tube(center, predictor_slope, anchor, width, inverse, reference_radius):
    offset = Interval(-width, width)
    boundary = anchor + offset
    prediction = flip.add(center, flip.scale(offset, predictor_slope))
    # The preconditioned predictor residual is bounded at the nominal boundary
    # and by its derivative along the entire predictor path.
    residual, _, _ = flip.flip_system(center, boundary=anchor)
    _, predictor_jacobian, _ = flip.flip_system(prediction, boundary=boundary)
    derivative = flip.add(
        matvec(predictor_jacobian, predictor_slope),
        boundary_partial(prediction, boundary),
    )
    defect = [
        x.abs_bound() + ceildiv(width * y.abs_bound(), SCALE)
        for x, y in zip(
            matvec(inverse, residual), matvec(inverse, derivative), strict=True
        )
    ]
    radii = [2 * max(d, r, 1) for d, r in zip(defect, reference_radius, strict=True)]
    for _ in range(8):
        tube = flip.add(prediction, [Interval(-r, r) for r in radii])
        _, tube_jacobian, planar = flip.flip_system(tube, boundary=boundary)
        errors = preconditioned_error(tube_jacobian, inverse)
        grow = [sum(e * r for e, r in zip(row, radii, strict=True)) for row in errors]
        if all(
            d * SCALE + g < r * SCALE
            for d, g, r in zip(defect, grow, radii, strict=True)
        ):
            break
        radii = [
            max(r, 1 + ceildiv(102 * (d * SCALE + g), 100 * SCALE))
            for d, g, r in zip(defect, grow, radii, strict=True)
        ]
    else:
        raise ArithmeticError("uniform flip contraction failed")
    contraction = max(ceildiv(g, r) for g, r in zip(grow, radii, strict=True))

    return tube, tube_jacobian, planar, radii, defect, contraction


def certify_boundary_interval(width_bits, subcells):
    reference, inverse, jacobian, _, _, _ = flip.certify_zero(
        json.loads(flip.INPUT.read_text())
    )
    nominal = flip.orbit.BOUNDARY
    anchor = point(nominal)
    center = flip.midpoints(reference)
    width = SCALE >> width_bits
    offset = Interval(-width, width)
    boundary = anchor + offset

    anchor_rhs = [-entry for entry in boundary_partial(reference, anchor)]
    predictor_slope = flip.midpoints(flip.solve_linear(inverse, jacobian, anchor_rhs))

    reference_radius = [
        x.abs_bound() for x in flip.add(center, flip.scale(-ONE, reference))
    ]
    tube, tube_jacobian, planar, radii, defect, contraction = contract_tube(
        center, predictor_slope, anchor, width, inverse, reference_radius
    )
    rhs = [-entry for entry in boundary_partial(tube, boundary)]
    sensitivity = preconditioned_solver(tube_jacobian, inverse, radii)(rhs)[-1]
    if sensitivity.lo <= 0:
        raise ArithmeticError("uniform positive boundary sensitivity not proved")

    matrices, _, surfaces = flip.dynamics(tube[-1], boundary=boundary)
    covers, _ = flip.orbit.check_guard_enclosures(
        tube[:-1], matrices, {name: row for name, (row, _) in surfaces.items()}
    )
    margin = tube[2] - boundary
    if margin.lo <= 0 or flip.orbit.check_itinerary(flip.SEGMENTS) != 1:
        raise ArithmeticError("safe one-activation periodic orbit not proved")
    other = ONE + planar[0][0] + planar[1][1]
    if other.abs_bound() >= SCALE:
        raise ArithmeticError("noncritical multiplier not proved inside the unit disk")
    crossing = flip.crossing_speed(inverse, tube_jacobian, other)
    if crossing.hi >= 0:
        raise ArithmeticError("uniform gain crossing not proved negative")
    left_gain = center[-1] + Interval(-width, -width) * predictor_slope[-1]
    right_gain = center[-1] + Interval(width, width) * predictor_slope[-1]
    correction = Interval(-radii[-1], radii[-1])
    half_width = Q(width, SCALE)
    result = {
        "boundary_interval_exact": [
            str(nominal - half_width),
            str(nominal + half_width),
        ],
        "boundary_half_width_exact": f"2^-{width_bits}",
        "left_critical_gain": flip.bounds(left_gain + correction),
        "right_critical_gain": flip.bounds(right_gain + correction),
        "critical_gain": flip.bounds(tube[-1]),
        "critical_gain_derivative_wrt_boundary": flip.bounds(sensitivity),
        "noncritical_multiplier": flip.bounds(other),
        "critical_multiplier_derivative_wrt_gain": flip.bounds(crossing),
        "initial_safety_margin": flip.bounds(margin),
        "predictor_defect_upper_dyadic_numerator": max(defect),
        "correction_radius_dyadic_numerator_max": max(radii),
        "weighted_contraction_upper": flip.orbit.upper(contraction),
        "dyadic_denominator": SCALE,
        "guard_cover_cells": covers,
    }
    if subcells == 1:
        cubic = coefficient(tube, matrices, surfaces)
        if cubic.hi >= 0:
            raise ArithmeticError(
                f"uniform supercritical sign not proved: {flip.bounds(cubic)}"
            )
    else:
        # Every local root is in the verified full continuation tube,
        # so its cubic bound belongs to the same critical curve.
        local_width = width // subcells
        cubics = []
        for i in range(subcells):
            shift = Interval(
                (2 * i + 1) * local_width - width, (2 * i + 1) * local_width - width
            )
            local_anchor = anchor + shift
            global_prediction = flip.add(center, flip.scale(shift, predictor_slope))
            local_center = flip.midpoints(global_prediction)
            for _ in range(2):
                local_residual, _, _ = flip.flip_system(
                    local_center, boundary=local_anchor
                )
                local_center = flip.midpoints(
                    flip.add(
                        local_center, flip.scale(-ONE, matvec(inverse, local_residual))
                    )
                )
            _, local_jacobian, _ = flip.flip_system(local_center, boundary=local_anchor)
            local_rhs = [
                -entry for entry in boundary_partial(local_center, local_anchor)
            ]
            local_slope = flip.midpoints(
                flip.solve_linear(inverse, local_jacobian, local_rhs)
            )
            local, _, _, local_radii, _, _ = contract_tube(
                local_center,
                local_slope,
                local_anchor,
                local_width,
                inverse,
                [0] * len(center),
            )
            displacement = flip.add(
                flip.add(local_center, flip.scale(-ONE, global_prediction)),
                flip.scale(
                    Interval(-local_width, local_width),
                    flip.add(local_slope, flip.scale(-ONE, predictor_slope)),
                ),
            )
            if any(
                d.abs_bound() + r > s
                for d, r, s in zip(displacement, local_radii, radii, strict=True)
            ):
                raise ArithmeticError(
                    f"cubic subcell {i + 1} not included in the full curve tube"
                )
            local_boundary = local_anchor + Interval(-local_width, local_width)
            m, _, g = flip.dynamics(local[-1], boundary=local_boundary)
            value = coefficient(local, m, g)
            if value.hi >= 0:
                raise ArithmeticError(
                    f"cubic sign unproved in subcell {i + 1}: {flip.bounds(value)}"
                )
            cubics.append(value)
        cubic = Interval(min(x.lo for x in cubics), max(x.hi for x in cubics))
    result["unit_eigenvector_cubic_coefficient"] = flip.bounds(cubic)
    result["cubic_subcells"] = subcells
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width-bits", type=int, default=29)
    parser.add_argument("--subcells", type=int, default=32)
    args = parser.parse_args()
    width_bits = args.width_bits
    if not 1 <= width_bits <= 128:
        parser.error("--width-bits must be between 1 and 128")
    if args.subcells < 1 or (SCALE >> width_bits) % args.subcells:
        parser.error("--subcells must evenly divide the dyadic half width")
    result = certify_boundary_interval(width_bits, args.subcells)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

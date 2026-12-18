#!/usr/bin/env python3
"""Verify a gain interval below the flip with an attracting primary orbit."""

import json

import certify_flip as flip
import certify_orbit as orbit
import certify_primary_branch as primary
from dyadic import ONE, SCALE, ZERO, Interval, dot, point


def main():
    critical, augmented_inverse, *_ = flip.certify_zero(
        json.loads(flip.INPUT.read_text())
    )
    center = flip.midpoints(critical)
    q, gain = center[:-1], center[-1]
    offsets = Interval(-(SCALE // 2**20), SCALE // 2**30)
    gain_range = gain + offsets
    inverse = flip.primary_preconditioner(augmented_inverse)
    tangent, radius, contraction, cells = primary.interval_tube(
        q, inverse, gain, offsets
    )
    correction = Interval(-radius, radius)
    critical_prediction = flip.add(q, flip.scale(critical[-1] - gain, tangent))
    distance = flip.add(critical[:-1], flip.scale(-ONE, critical_prediction))
    if (
        flip.row_norm(distance) > radius
        or critical[-1].lo < gain_range.lo
        or critical[-1].hi > gain_range.hi
    ):
        raise ArithmeticError(
            "critical orbit not connected to the primary stability window"
        )
    enclosure = flip.add(
        flip.add(q, flip.scale(offsets, tangent)), [correction] * flip.N
    )
    _, jacobian, _ = flip.flip_system(enclosure + [gain_range])
    q_jacobian = [row[:-1] for row in jacobian[:-1]]
    gain_partial = [-row[-1] for row in jacobian[:-1]]
    q_prime = flip.solve_linear(inverse, q_jacobian, gain_partial)
    det_slope = jacobian[-1][-1] + dot(jacobian[-1][:-1], q_prime)
    matrices, _, _ = flip.dynamics(gain_range)
    divergence = sum(
        (
            sum((matrix[i][i] for i in range(3)), ZERO) * duration
            for matrix, duration in zip(matrices, enclosure[3::4], strict=True)
        ),
        ZERO,
    )
    safety_margin = enclosure[2] - point(orbit.BOUNDARY)
    if det_slope.hi >= 0 or divergence.hi >= 0 or safety_margin.lo <= 0:
        raise ArithmeticError(
            f"uniform conditions failed: slope={flip.bounds(det_slope)}, "
            f"divergence={flip.bounds(divergence)}, safety={flip.bounds(safety_margin)}"
        )
    print(
        json.dumps(
            {
                "attracting_gain_interval": [
                    orbit.upper(gain_range.lo),
                    orbit.decimal_bound(critical[-1].lo - 1, False),
                ],
                "det_I_plus_DP_derivative": flip.bounds(det_slope),
                "integral_divergence": flip.bounds(divergence),
                "section_safety_margin_lower": orbit.decimal_bound(
                    safety_margin.lo, False
                ),
                "contraction_upper": orbit.upper(contraction),
                "guard_cover_cells": cells,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

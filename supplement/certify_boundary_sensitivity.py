#!/usr/bin/env python3
"""Enclose the derivative of the critical gain with respect to the safety boundary."""

import json

import certify_flip as flip
from dyadic import point


def main():
    data = json.loads(flip.INPUT.read_text())
    box, preconditioner, jac, _, _, _ = flip.certify_zero(data)
    boundary = point(flip.orbit.BOUNDARY)
    _, partials, _ = flip.flip_system(box[:-1] + [boundary], fixed_gain=box[-1])
    tangent = flip.solve_linear(preconditioner, jac, [-row[-1] for row in partials])
    if tangent[-1].lo <= 0 <= tangent[-1].hi:
        raise ArithmeticError("sensitivity sign not proved")
    print(json.dumps({"boundary": str(flip.orbit.BOUNDARY),
                      "critical_gain_derivative_wrt_boundary": flip.bounds(tangent[-1])},
                     indent=2))


if __name__ == "__main__":
    main()

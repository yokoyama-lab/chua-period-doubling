#!/usr/bin/env python3
"""Enumerate safe equilibria at the paper's fixed boundary for all positive gains."""

from fractions import Fraction as Q
import json

from certify_orbit import BOUNDARY, field


def det3(matrix):
    a, b, c = matrix
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def equilibrium(rows):
    linear = [list(map(Q, row[:3])) for row in rows[:3]]
    offset = [-Q(row[3]) for row in rows[:3]]
    determinant = det3(linear)
    if determinant == 0:
        raise ArithmeticError("affine equilibrium is not uniquely determined")
    state = [
        det3(
            [
                [offset[i] if k == j else v for k, v in enumerate(row)]
                for i, row in enumerate(linear)
            ]
        )
        / determinant
        for j in range(3)
    ]
    return linear, state


def in_diode(x, diode, *, strict=False):
    if diode < 0:
        return x < -1 if strict else x <= -1
    if diode > 0:
        return x > 1 if strict else x >= 1
    return -1 < x < 1 if strict else -1 <= x <= 1


def stability(linear, active):
    if active:
        # In the active mode the z row is (0, 0, -gain).
        # Only that diagonal entry depends on the gain.
        if linear[2] != [0, 0, -1]:
            raise ArithmeticError("unexpected normalized active matrix")
        a, b = linear[:2]
        constant = a[0] * b[1] - a[1] * b[0]
        if constant >= 0:
            raise ArithmeticError(
                "active planar factor requires a negative determinant"
            )
        return {
            "characteristic_factors": [
                ["1", "lambda"],
                ["1", str(-a[0] - b[1]), str(constant)],
            ],
            "eigenvalues_with_positive_real_part": 1,
        }
    cubic = [
        Q(1),
        -sum(linear[i][i] for i in range(3)),
        sum(
            linear[i][i] * linear[j][j] - linear[i][j] * linear[j][i]
            for i in range(3)
            for j in range(i + 1, 3)
        ),
        -det3(linear),
    ]
    _, a, b, c = cubic
    if a == 0:
        raise ArithmeticError("degenerate cubic Routh table")
    routh = [Q(1), a, b - c / a, c]
    if any(x == 0 for x in routh):
        raise ArithmeticError("degenerate cubic Routh table")
    signs = [x > 0 for x in routh]
    return {
        "characteristic_coefficients": list(map(str, cubic)),
        "routh_first_column": list(map(str, routh)),
        "eigenvalues_with_positive_real_part": sum(
            a != b for a, b in zip(signs[:-1], signs[1:], strict=True)
        ),
    }


def check_regime(diode, active):
    # Dividing the active z equation by the positive gain does not change
    # its equilibrium and makes gain=1 a convenient exact normalization.
    linear, state = equilibrium(field(diode, active, Q(1)))
    x, y, z = state
    result = {"diode": diode, "active": active, "state": list(map(str, state))}
    if active and z != BOUNDARY or not active and y != 0:
        raise ArithmeticError("unexpected equilibrium in one affine regime")
    if z < BOUNDARY:
        result["status"] = "outside_safety"
    elif not in_diode(x, diode):
        result["status"] = "outside_diode"
    elif active and y < 0:
        result["status"] = "outside_active_guard"
    else:
        # The off guard is negative for all positive gains if y=0
        # and z>BOUNDARY. The on guard is positive if h=0 and y>0.
        if not in_diode(x, diode, strict=True) or (y <= 0 if active else z <= BOUNDARY):
            raise ArithmeticError("admissible equilibrium lies on a switching guard")
        result.update(status="admissible", **stability(linear, active))
        if result["eigenvalues_with_positive_real_part"] == 0:
            raise ArithmeticError("admissible equilibrium has no unstable eigenvalue")
    return result


def main():
    cases = [
        check_regime(diode, active) for diode in (-1, 0, 1) for active in (False, True)
    ]
    print(
        json.dumps(
            {
                "boundary": str(BOUNDARY),
                "gain_scope": "lambda > 0",
                "checked_regimes": len(cases),
                "admissible_regimes": sum(
                    case["status"] == "admissible" for case in cases
                ),
                "cases": cases,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Prove existence and local attraction using dyadic interval enclosures.

SciPy proposes the shooting center and the preconditioner. The acceptance
checks use integer arithmetic. See README.md for the mathematical argument.
"""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from dyadic import (EXP_DEGREE, SCALE, ZERO, Interval, dot, exp_series, identity, inf_norm,
                    matmul, matvec, matrix_exp, point)


OUTPUT = Path(__file__).resolve().parent
INPUT = OUTPUT / "shooting_data.json"
BOUNDARY = Q(-317, 100)
DEFAULT_GAIN = Q(15)
GUARDS = {
    "left": (1, 0, 0, 1),       # x + 1
    "right": (1, 0, 0, -1),     # x - 1
    "section": (0, 1, 0, 0),    # y
}

# Horizontal diode region, filter status, surface at the segment's end.
SEGMENTS = (
    (0, False, "right"),
    (1, False, "filter"),
    (1, True, "filter"),
    (1, False, "right"),
    (0, False, "left"),
    (-1, False, "left"),
    (0, False, "left"),
    (-1, False, "left"),
    (0, False, "right"),
    (1, False, "right"),
    (0, False, "section"),
)


def guard_rows(gain):
    return GUARDS | {"filter": (0, Q(100, 7), -gain, gain * BOUNDARY)}


def field(diode, active, gain=DEFAULT_GAIN):
    """Homogeneous 4-by-4 matrix of one affine branch."""
    return (
        (Q(9, 7) if diode == 0 else -Q(18, 7), 9, 0, Q(27 * diode, 7)),
        (1, -1, 1, 0),
        (0, 0, -gain, gain * BOUNDARY) if active else (0, -Q(100, 7), 0, 0),
        (0, 0, 0, 0),
    )


def guess():
    import numpy as np

    data = np.loadtxt(OUTPUT / "orbit.csv", delimiter=",", skiprows=1)
    positions = np.column_stack((data[:, 1:4], np.ones(len(data))))
    guards = guard_rows(DEFAULT_GAIN)
    indices = [0]
    for _, _, guard in SEGMENTS[:-1]:
        values = positions @ np.asarray(guards[guard], dtype=float)
        crossings = np.flatnonzero(values[:-1] * values[1:] < 0)
        indices.append(next(i + 1 for i in crossings if i + 1 > indices[-1]))
    times = data[indices + [len(data) - 1], 0]
    return np.column_stack((positions[indices, :3], np.diff(times))).ravel()


def numerical_system(gain=DEFAULT_GAIN, segments=SEGMENTS):
    import numpy as np
    from scipy.linalg import expm

    fields = [np.asarray(field(diode, active, gain), dtype=float) for diode, active, _ in segments]
    rows = guard_rows(gain)
    guards = [np.asarray(rows[guard], dtype=float) for _, _, guard in segments]
    size = 4 * len(segments)

    def evaluate(values):
        states = values.reshape(-1, 4)
        residual, derivative = np.zeros(size), np.zeros((size, size))
        for j, (matrix, guard) in enumerate(zip(fields, guards, strict=True)):
            i, k = 4 * j, (4 * j + 4) % size
            transition = expm(matrix * states[j, 3])
            end = transition @ np.append(states[j, :3], 1)
            residual[i:i+3] = end[:3] - values[k:k+3]
            residual[i+3] = guard @ np.append(values[k:k+3], 1)
            derivative[i:i+3, i:i+3] = transition[:3, :3]
            derivative[i:i+3, i+3] = (matrix @ end)[:3]
            derivative[i:i+3, k:k+3] = -np.eye(3)
            derivative[i+3, k:k+3] = guard[:3]
        return residual, derivative

    return evaluate


def enclosure(states, gain, segments):
    """Enclose both the shooting equations and their full Jacobian."""
    size = len(states)
    residual = [ZERO] * size
    derivative = [[ZERO] * size for _ in range(size)]
    rows = guard_rows(gain)
    for j, (diode, active, guard) in enumerate(segments):
        i, k = 4 * j, (4 * j + 4) % size
        matrix = [[point(value) for value in row] for row in field(diode, active, gain)]
        terminal_guard = [point(value) for value in rows[guard]]
        transition = matrix_exp(matrix, states[i+3])
        end = matvec(transition, states[i:i+3] + [point(1)])
        speed = matvec(matrix, end)
        for component in range(3):
            residual[i+component] = end[component] - states[k+component]
            derivative[i+component][i:i+3] = transition[component][:3]
            derivative[i+component][i+3] = speed[component]
            derivative[i+component][k+component] = point(-1)
        residual[i+3] = dot(terminal_guard, states[k:k+3] + [point(1)])
        derivative[i+3][k:k+3] = terminal_guard[:3]
    return residual, derivative


def propose():
    from scipy.optimize import root

    evaluate = numerical_system()
    solution = root(evaluate, guess(), jac=True, tol=1e-11)
    return shooting_candidate(solution.x, evaluate(solution.x)[1])


def shooting_candidate(center, derivative):
    import numpy as np

    inverse = np.linalg.inv(derivative)
    return {
        "scale": SCALE,
        "center": [point(float(value)).lo for value in center],
        "preconditioner": [[point(float(value)).lo for value in row] for row in inverse],
    }


def check_shooting(data, gain=DEFAULT_GAIN, segments=SEGMENTS, radius_bits=28):
    size = 4 * len(segments)
    center_values, matrix = data["center"], data["preconditioner"]
    stored_scale = data["scale"]
    if (
        type(stored_scale) is not int or stored_scale <= 0 or SCALE % stored_scale != 0
        or len(center_values) != size
        or len(matrix) != size
        or any(len(row) != size for row in matrix)
        or any(type(x) is not int for x in center_values)
        or any(type(x) is not int for row in matrix for x in row)
    ):
        raise ValueError("invalid dyadic shooting data")
    unit = SCALE // stored_scale
    center = [Interval(x * unit, x * unit) for x in center_values]
    inverse = [[Interval(x * unit, x * unit) for x in row] for row in matrix]
    radius = SCALE // 2**radius_bits
    box = [value + Interval(-radius, radius) for value in center]
    residual, _ = enclosure(center, gain, segments)
    _, derivative = enclosure(box, gain, segments)
    defect = max(value.abs_bound() for value in matvec(inverse, residual))
    product = matmul(inverse, derivative)
    error = [[a - b for a, b in zip(row_a, row_b, strict=True)]
             for row_a, row_b in zip(identity(len(box)), product, strict=True)]
    contraction = inf_norm(error)
    if defect * SCALE + contraction * radius >= radius * SCALE:
        raise ArithmeticError("shooting map failed the contraction-inclusion bound")
    return box, radius, defect, contraction


def check_guards(box, gain=DEFAULT_GAIN, segments=SEGMENTS):
    matrices = [[[point(value) for value in row] for row in field(diode, active, gain)]
                for diode, active, _ in segments]
    rows = {name: [point(value) for value in row]
            for name, row in guard_rows(gain).items()}
    return check_guard_enclosures(box, matrices, rows, segments)


def check_itinerary(segments):
    """Check that each listed guard connects the two adjacent affine regions."""
    if not segments or segments[-1][2] != "section":
        raise ValueError("the final segment must return to the section")
    if any(diode not in (-1, 0, 1) or type(active) is not bool
           for diode, active, _ in segments):
        raise ValueError("invalid diode region or filter status")
    diode_changes = {"left": {-1, 0}, "right": {0, 1}}
    activations = 0
    for j, (diode, active, surface) in enumerate(segments):
        next_diode, next_active, _ = segments[(j + 1) % len(segments)]
        if surface in diode_changes:
            valid = {diode, next_diode} == diode_changes[surface] and active == next_active
        elif surface == "filter":
            valid = diode == next_diode and active != next_active
        else:
            valid = surface == "section" and diode == next_diode and active == next_active
        if not valid:
            raise ValueError(f"guard does not connect the listed regions in segment {j}")
        activations += not active and next_active
    return activations


def check_guard_enclosures(box, matrices, rows, segments=SEGMENTS, *,
                           degree=EXP_DEGREE, filter_concavity=False, terminal_state=None):
    """A dyadic time cover checks strict signs, or derivative signs at ends."""
    check_itinerary(segments)
    counts = []
    switches = []
    for j, (diode, active, end_surface) in enumerate(segments):
        start_surface = segments[j-1][2]
        concave = filter_concavity and active and start_surface == end_surface == "filter"
        initial = box[4*j:4*j+3] + [point(1)]
        duration = box[4*j+3]
        if duration.lo <= 0:
            raise ArithmeticError("nonpositive segment duration")
        matrix = matrices[j]
        guard_signs = (("left", diode >= 0), ("right", diode == 1), ("filter", active))
        guards = [(name, [value if positive else -value for value in rows[name]])
                  for name, positive in guard_signs]
        todo = [(0, SCALE, 0)]
        count = 0
        while todo:
            a, b, depth = todo.pop()
            time = duration * Interval(a, b)
            midpoint = (time.lo + time.hi) // 2
            offset = Interval(time.lo - midpoint, time.hi - midpoint)
            reference = matvec(matrix_exp(matrix, Interval(midpoint, midpoint), degree), initial)
            correction = exp_series([[entry * offset for entry in row] for row in matrix], degree)
            state = matvec(correction, reference)
            speed = matvec(matrix, state)
            valid = True
            for name, row in guards:
                if concave and name == "filter":
                    # Strict concavity and two zero endpoints imply a positive interior.
                    bound = -dot(row, matvec(matrix, speed))
                elif a == 0 and name == start_surface and b != SCALE:
                    bound = dot(row, speed)
                elif b == SCALE and name == end_surface and a != 0:
                    bound = -dot(row, speed)
                elif (a == 0 and name == start_surface) or (b == SCALE and name == end_surface):
                    valid = False
                    break
                else:
                    bound = dot(row, reference) + offset * dot(row, speed)
                if bound.lo <= 0:
                    valid = False
                    break
            if valid:
                count += 1
            elif depth == 18:
                raise ArithmeticError(f"could not prove guard signs in segment {j}")
            else:
                middle = (a + b) // 2
                todo.extend(((a, middle, depth+1), (middle, b, depth+1)))

        end_index = 4 * ((j + 1) % len(segments))
        end = box[end_index:end_index+3] + [point(1)]
        if terminal_state is not None and j == len(segments) - 1:
            end = terminal_state
        speed = matvec(matrix, end)
        normal = rows[end_surface][:3]
        denominator = dot(normal, speed[:3])
        reciprocal = denominator.reciprocal()
        if end_surface == "section" and denominator.lo <= 0:
            raise ArithmeticError("return to y=0 is not upward")
        projection = [[entry - velocity * normal_entry * reciprocal
                       for entry, normal_entry in zip(row, normal, strict=True)]
                      for row, velocity in zip(identity(3), speed[:3], strict=True)]
        transition = matrix_exp(matrix, duration, degree)
        switches.append(matmul(projection, [row[:3] for row in transition[:3]]))
        counts.append(count)
    return counts, switches


def return_derivative(switches):
    derivative = identity(3)
    for switch in switches:
        derivative = matmul(switch, derivative)
    return [[derivative[i][j] for j in (0, 2)] for i in (0, 2)]


def verify_attraction(switches):
    planar = return_derivative(switches)
    power = identity(2)
    for exponent in range(1, 9):
        power = matmul(planar, power)
        norm = inf_norm(power)
        if norm < SCALE:
            return exponent, norm
    raise ArithmeticError("failed to bound the spectrum of the return derivative")


def decimal_bound(value, upward):
    """Report an outward-rounded decimal with 12 places, using integers."""
    places = 10**12
    units = -((-value * places) // SCALE) if upward else value * places // SCALE
    sign = "-" if units < 0 else ""
    whole, fraction = divmod(abs(units), places)
    return f"{sign}{whole}.{fraction:012d}"


def upper(value):
    return decimal_bound(value, upward=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--propose", action="store_true", help="regenerate the dyadic shooting candidate")
    args = parser.parse_args()
    data = propose() if args.propose else json.loads(INPUT.read_text())
    box, radius, defect, contraction = check_shooting(data)
    cover, switches = check_guards(box)
    exponent, spectral_bound = verify_attraction(switches)
    period = sum(box[3::4], ZERO)
    result = {
        "segments": len(SEGMENTS),
        "period_lower": decimal_bound(period.lo, upward=False),
        "period_upper": upper(period.hi),
        "shooting_radius": upper(radius),
        "shooting_residual_upper": upper(defect),
        "shooting_contraction_upper": upper(contraction),
        "guard_cover_cells": cover,
        "return_derivative_power": exponent,
        "return_derivative_power_norm_upper": upper(spectral_bound),
    }
    content = json.dumps(result, indent=2) + "\n"
    if args.propose:
        INPUT.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    (OUTPUT / "periodic_certificate.json").write_text(content)
    print(content, end="")


if __name__ == "__main__":
    main()

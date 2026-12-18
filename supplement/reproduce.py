#!/usr/bin/env python3
"""Numerical reproduction of Fig. 6 in IEICE MSS2025-69 / NLP2025-150."""

import json
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp


INITIAL = (1.0, 0.0, -2.5)
BOUNDARY = -3.17
END_TIME = 2000.0
TAIL_START = 1500.0
OUTPUT = Path(__file__).resolve().parent


def adaptive_rhs(_time, state):
    """Equations (8), (9), (13), and (14) as printed."""
    x, y, z = state
    resistance = (2 / 7) * x - (3 / 14) * (abs(x + 1) - abs(x - 1))
    open_loop_z = -(14 + 2 / 7) * y
    control = max(0.0, -open_loop_z - 15 * (z - BOUNDARY))
    return 9 * (y - resistance), x - y + z, open_loop_z + control


def section(_time, state):
    return state[1]


section.direction = 1


def integrate(rhs, method, max_step):
    solution = solve_ivp(
        rhs, (0, END_TIME), INITIAL, method=method, events=section,
        dense_output=True, rtol=1e-11, atol=1e-13, max_step=max_step,
    )
    if not solution.success:
        raise RuntimeError(solution.message)
    crossings = np.column_stack((solution.t_events[0], solution.y_events[0]))
    return solution, crossings


def piecewise_rhs(_time, state):
    """Equivalent piecewise-affine field, used by the independent LSODA run."""
    x, y, z = state
    if x > 1:
        diode = (2 * x - 3) / 7
    elif x < -1:
        diode = (2 * x + 3) / 7
    else:
        diode = -x / 7
    return (9 * (y - diode), x - y + z, max(-100 * y / 7, -15 * (z + 3.17)))


def recurrence(crossings):
    tail = crossings[crossings[:, 0] >= TAIL_START]
    for stride in range(1, min(40, len(tail) // 4) + 1):
        differences = tail[stride:] - tail[:-stride]
        discrepancy = float(np.max(np.linalg.norm(differences[:, 1:], axis=1)))
        spread = float(np.ptp(differences[:, 0]))
        if discrepancy < 5e-5 and spread < 5e-5:
            return {
                "crossings_per_period": stride,
                "period": float(np.mean(differences[:, 0])),
                "period_spread": spread,
                "max_section_return_error": discrepancy,
                "crossings_in_tail": len(tail),
            }
    raise RuntimeError("No recurrent cycle identified in the late-time section")


def main():
    solution, crossings = integrate(adaptive_rhs, "DOP853", 0.1)
    independent, other_crossings = integrate(piecewise_rhs, "LSODA", 0.05)
    results = {"DOP853": recurrence(crossings), "LSODA": recurrence(other_crossings)}
    sample_times = np.linspace(0, END_TIME, 100_001)
    results["DOP853"]["min_sampled_z"] = float(solution.sol(sample_times)[2].min())
    results["LSODA"]["min_sampled_z"] = float(independent.sol(sample_times)[2].min())
    reference, verification = results.values()
    stride = reference["crossings_per_period"]
    if (
        abs(verification["period"] - reference["period"]) > 1e-6
        or verification["crossings_per_period"] != stride
    ):
        raise RuntimeError("DOP853 and LSODA disagree on the periodic orbit")
    target = crossings[-stride:, 1:]
    cycle = other_crossings[-stride:, 1:]
    section_error = min(
        np.max(np.linalg.norm(target - np.roll(cycle, shift, axis=0), axis=1))
        for shift in range(stride)
    )
    if section_error > 2e-6:
        raise RuntimeError("DOP853 and LSODA disagree on the section points")
    verification["max_section_error_vs_DOP853"] = float(section_error)

    start, end = crossings[-1 - stride, 0], crossings[-1, 0]
    cycle_times = np.linspace(start, end, 1601)
    cycle_samples = solution.sol(cycle_times)
    cycle_control = np.maximum(0.0, (100 / 7) * cycle_samples[1] - 15 * (cycle_samples[2] - BOUNDARY))
    np.savetxt(
        OUTPUT / "orbit.csv", np.column_stack((cycle_times - start, cycle_samples.T, cycle_control)),
        fmt="%.12g", delimiter=",", header="time,x,y,z,u", comments="",
    )
    content = json.dumps(results, indent=2, ensure_ascii=False) + "\n"
    (OUTPUT / "result.json").write_text(content)
    print(content, end="")


if __name__ == "__main__":
    main()

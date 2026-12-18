#!/usr/bin/env python3
"""Continue the Figure 6 cycle and check representative gains by intervals."""

import argparse
import json
from fractions import Fraction as Q

import certify_orbit as cert
from dyadic import ZERO, point


DATA = cert.OUTPUT / "gain_data.json"
CASES = (
    (Q(76, 5), cert.SEGMENTS, 28),
    (Q(153, 10), cert.SEGMENTS, 28),
    (Q(153, 10), cert.SEGMENTS * 2, 40),
)


def shooting_root(gain, initial, segments=cert.SEGMENTS):
    import numpy as np
    from scipy.optimize import root

    evaluate = cert.numerical_system(gain, segments)
    values = root(evaluate, initial, jac=True, tol=1e-11).x
    residual, derivative = evaluate(values)
    if np.linalg.norm(residual, np.inf) > 1e-9 or min(values[3::4]) <= 0:
        raise ArithmeticError(f"failed to follow the shooting solution at gain {gain}")
    return values, derivative


def check_cycle(gain, data, segments, radius_bits):
    box, _, _, _ = cert.check_shooting(data, gain, segments, radius_bits=radius_bits)
    _, maps = cert.check_guards(box, gain, segments)
    (a, b), (c, d) = cert.return_derivative(maps)
    trace = a + d
    det = a*d - b*c
    jury = (point(1) + trace + det, point(1) - trace + det, point(1) - det)
    period = sum(box[3::4], ZERO)
    result = {
        "gain": float(gain),
        "segments": len(segments),
        "period": [cert.decimal_bound(period.lo, False), cert.upper(period.hi)],
        "characteristic_at_minus_one": [cert.decimal_bound(jury[0].lo, False),
                                        cert.upper(jury[0].hi)],
        "jury_lower": [cert.decimal_bound(value.lo, False) for value in jury],
        "attracting": all(value.lo > 0 for value in jury),
        "unstable": jury[0].hi < 0,
    }
    if segments == cert.SEGMENTS * 2:
        first, second = [4 * i for i, (_, active, _) in enumerate(segments) if active]
        distinct = any(
            (box[first + k] - box[second + k]).lo > 0
            or (box[second + k] - box[first + k]).lo > 0
            for k in range(3)
        )
        if not distinct:
            raise ArithmeticError("could not distinguish the two entries into the active filter")
        result["distinct_filter_on_entries"] = distinct
    return result


def multiplier_plus_one(gain, initial):
    import numpy as np
    from scipy.linalg import expm

    states = shooting_root(Q(gain), initial)[0].reshape(-1, 4)
    rows = cert.guard_rows(Q(gain))
    jacobian = np.eye(3)
    for j, (diode, active, end_surface) in enumerate(cert.SEGMENTS):
        matrix = np.asarray(cert.field(diode, active, Q(gain)), dtype=float)
        velocity = (matrix @ np.append(states[(j+1) % len(states), :3], 1))[:3]
        n = np.asarray(rows[end_surface][:3], dtype=float)
        projection = np.eye(3) - np.outer(velocity, n) / (n @ velocity)
        jacobian = projection @ expm(matrix * states[j, 3])[:3, :3] @ jacobian
    return float(1 + min(np.linalg.eigvals(jacobian[np.ix_([0, 2], [0, 2])]).real))


def double_guess(gain, base):
    import numpy as np
    from scipy.integrate import solve_ivp

    def rhs(_time, state):
        x, y, z = state
        diode = 2*x/7 - (3/14)*(abs(x+1)-abs(x-1))
        return 9*(y-diode), x-y+z, max(-100*y/7, -float(gain)*(z-float(cert.BOUNDARY)))

    def plane(row):
        coefficients = np.asarray(row, dtype=float)
        return lambda _time, state: coefficients[:3] @ state + coefficients[3]

    detectors = {name: plane(row) for name, row in cert.guard_rows(gain).items()}
    detectors["section"].direction = 1
    initial = base[:3] + [0.01, 0, 0]
    solution = solve_ivp(rhs, (0, 950), initial, method="DOP853",
                         events=list(detectors.values()), rtol=2e-11, atol=2e-13,
                         max_step=0.1, dense_output=True)
    events = dict(zip(detectors, solution.t_events, strict=True))
    crossings = solution.sol(events["section"])
    near = ((np.abs(crossings[0] - base[0]) < .08)
            & (np.abs(crossings[2] - base[2]) < .08))
    start, middle, end = events["section"][near][-3:]
    times = [start]
    for _, _, surface in (cert.SEGMENTS * 2)[:-1]:
        times.append(middle if surface == "section" else
                     next(t for t in events[surface] if t > times[-1] + 1e-8))
    if not (solution.success and np.all(np.diff(times + [end]) > 0)):
        raise ArithmeticError("failed to sample the proposed doubled orbit")
    return np.column_stack((solution.sol(times).T, np.diff(times + [end]))).ravel()


def propose():
    import numpy as np
    from scipy.optimize import brentq

    saved = json.loads(cert.INPUT.read_text())
    base = np.asarray(saved["center"], dtype=float) / float(saved["scale"])
    low, high = CASES[0][0], CASES[1][0]
    below = shooting_root(low, base)
    above = shooting_root(high, base)
    estimated = brentq(lambda gain: multiplier_plus_one(gain, base), float(low), float(high))
    doubled = shooting_root(high, double_guess(high, above[0]), CASES[2][1])
    return {
        "candidates": [cert.shooting_candidate(*shot) for shot in (below, above, doubled)],
        "numerical_minus_one_gain": estimated,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--propose", action="store_true", help="regenerate candidates with SciPy")
    args = parser.parse_args()
    data = propose() if args.propose else json.loads(DATA.read_text())
    cycles = [check_cycle(gain, candidate, segments, radius_bits)
              for (gain, segments, radius_bits), candidate in
              zip(CASES, data["candidates"], strict=True)]
    primary_low, primary_high, doubled = cycles
    if not (primary_low["attracting"] and primary_high["unstable"] and doubled["attracting"]):
        raise ArithmeticError("failed to certify the stability claims")
    if args.propose:
        DATA.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(json.dumps({"cycles": cycles,
                      "numerical_minus_one_gain": data["numerical_minus_one_gain"]}, indent=2))


if __name__ == "__main__":
    main()

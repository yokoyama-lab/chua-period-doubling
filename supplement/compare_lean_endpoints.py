#!/usr/bin/env python3
"""Compare Lean and Python endpoints for matrix exponentials and shooting.

Use Lean and Mathlib v4.31.0 with Mathlib's dependency libraries in LEAN_PATH,
or run the command under `lake env` in a matching Mathlib project. Local Lean
modules are built in a temporary directory. No SciPy or NumPy is required.
"""

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import tempfile

from certify_orbit import DEFAULT_GAIN, INPUT, SEGMENTS, enclosure, field, guard_rows
from dyadic import EXP_DEGREE, Interval, SCALE, identity, inf_norm, matrix_exp, matmul, matvec, point


SOURCE = Path(__file__).resolve().parent
MODULES = (
    "Dyadic", "MatrixExpBounds", "DyadicMatrixExp", "ScaledMatrixExp",
    "CenteredMatrixExp", "TabulatedMatrixExp", "Shooting", "DyadicShooting",
)


def scale_counts(matrix, time):
    center = (time.lo + time.hi) // 2
    counts = []
    for factor in (Interval(center, center), Interval(time.lo - center, time.hi - center)):
        scaled = [[entry * factor for entry in row] for row in matrix]
        count = 0
        while inf_norm(scaled) > SCALE // 2:
            scaled = [[entry.div_nat(2) for entry in row] for row in scaled]
            count += 1
        counts.append(count)
    return counts


def cases():
    yield "rotation-wide-time", [[point(0), point(1)], [point(-1), point(0)]], Interval(
        -3 * SCALE // 4, 11 * SCALE // 4
    ), 18
    yield "fractional-point-time", [
        [point(Fraction(1, 3)), point(-2)], [point(Fraction(1, 7)), point(-1)],
    ], point(3), EXP_DEGREE
    data = json.loads(INPUT.read_text())
    unit = SCALE // data["scale"]
    radius = SCALE // 2**28
    for index, (diode, active, _) in enumerate(SEGMENTS):
        matrix = [[point(x) for x in row] for row in field(diode, active, DEFAULT_GAIN)]
        time = data["center"][4 * index + 3] * unit
        yield f"figure6-segment-{index + 1:02d}-point", matrix, Interval(time, time), EXP_DEGREE
        yield f"figure6-segment-{index + 1:02d}-box", matrix, Interval(
            time - radius, time + radius
        ), EXP_DEGREE


def endpoints(matrix):
    return [value for row in matrix for entry in row for value in (entry.lo, entry.hi)]


def run_lean(command, timeout, env):
    try:
        result = subprocess.run(command, check=False, capture_output=True, text=True,
                                timeout=timeout, cwd=SOURCE, env=env)
    except subprocess.TimeoutExpired:
        return "timed_out", ""
    except OSError as error:
        return "failed", str(error)
    if result.returncode != 0:
        return "failed", result.stdout + result.stderr
    return "completed", result.stdout.strip()


def shooting_inputs(radius=0):
    data = json.loads(INPUT.read_text())
    unit = SCALE // data["scale"]
    center = [Interval(x * unit, x * unit) for x in data["center"]]
    inverse = [[Interval(x * unit, x * unit) for x in row] for row in data["preconditioner"]]
    box = [value + Interval(-radius, radius) for value in center]
    guards = guard_rows(DEFAULT_GAIN)
    lines = [endpoints(inverse)]
    for index, (diode, active, guard) in enumerate(SEGMENTS):
        i = 4 * index
        k = (i + 4) % len(center)
        matrix = [[point(x) for x in row] for row in field(diode, active, DEFAULT_GAIN)]
        time = box[i + 3]
        current = box[i:i + 3] + [point(1)]
        next_state = box[k:k + 3] + [point(1)]
        terminal_guard = [point(x) for x in guards[guard]]
        lines.append([
            EXP_DEGREE, *scale_counts(matrix, time), time.lo, time.hi, *endpoints(matrix),
            *endpoints([current, next_state, terminal_guard]),
        ])
    return box, inverse, lines


def write_integers(path, lines):
    path.write_text("\n".join(" ".join(map(str, line)) for line in lines) + "\n")


def verify_shooting(lean, path, timeout, env):
    payload = path / "shooting.txt"
    center, inverse, lines = shooting_inputs()
    write_integers(payload, lines)
    status, output = run_lean([
        lean, "--run", str(SOURCE / "ReplayShooting.lean"), str(payload),
    ], timeout, env)
    if status != "completed":
        return {"status": status, "diagnostics": output}
    residual, _ = enclosure(center, DEFAULT_GAIN, SEGMENTS)
    preconditioned = matvec(inverse, residual)
    expected = [endpoints([residual]), endpoints([preconditioned]),
                [max(row.abs_bound() for row in preconditioned)]]
    try:
        actual = [list(map(int, line.split())) for line in output.splitlines()]
        if len(actual) != 3 or any(len(a) != len(b) for a, b in zip(actual, expected, strict=True)):
            raise ValueError("unexpected shooting result dimensions")
    except ValueError as error:
        return {"status": "failed", "diagnostics": str(error)}
    if actual != expected:
        return {"status": "mismatch", "lean": actual, "python": expected}
    return {
        "status": "matched", "residual_coordinates": len(residual),
        "preconditioned_coordinates": len(preconditioned),
        "defect_numerator": actual[2][0], "defect_denominator": SCALE,
    }


def verify_jacobian(lean, path, timeout, env, defect):
    radius = SCALE // 2**28
    box, inverse, lines = shooting_inputs(radius)
    payload = path / "jacobian.txt"
    command = [lean, "--run", str(SOURCE / "ReplayShootingJacobian.lean")]
    segments = []
    checks = []
    for start in range(1, len(lines), 3):
        batch = lines[start:start + 3]
        write_integers(payload, batch)
        status, output = run_lean([*command, "segments", str(payload)], timeout, env)
        item = {"segments": list(range(start, start + len(batch))), "status": status}
        checks.append(item)
        if status != "completed":
            return {"status": status, "batches": checks, "diagnostics": output}
        data = output.splitlines()
        if len(data) != len(batch):
            return {"status": "failed", "batches": checks, "diagnostics": "wrong segment count"}
        segments.extend(data)
    payload.write_text(" ".join(map(str, lines[0])) + "\n" + "\n".join(segments) + "\n")
    status, output = run_lean([*command, "jacobian", str(payload)], timeout, env)
    if status != "completed":
        return {"status": status, "batches": checks, "diagnostics": output}
    _, jacobian = enclosure(box, DEFAULT_GAIN, SEGMENTS)
    product = matmul(inverse, jacobian)
    error = [[a - b for a, b in zip(irow, prow, strict=True)]
             for irow, prow in zip(identity(len(box)), product, strict=True)]
    expected = [endpoints(jacobian), endpoints(error), [inf_norm(error)]]
    try:
        actual = [list(map(int, line.split())) for line in output.splitlines()]
        if len(actual) != 3 or any(len(a) != len(b) for a, b in zip(actual, expected, strict=True)):
            raise ValueError("unexpected Jacobian result dimensions")
    except ValueError as error:
        return {"status": "failed", "batches": checks, "diagnostics": str(error)}
    if actual != expected:
        return {"status": "mismatch", "batches": checks, "lean": actual, "python": expected}
    contraction = actual[2][0]
    return {
        "status": "matched", "batches": checks, "jacobian_endpoints": len(actual[0]),
        "error_matrix_endpoints": len(actual[1]), "contraction_numerator": contraction,
        "contraction_denominator": SCALE,
        "contraction_inclusion": defect is not None and defect * SCALE + contraction * radius < radius * SCALE,
    }


def verify(lean, timeout, batch_size, check_jacobian):
    corpus = list(cases())
    report = {
        "cases_expected": len(corpus), "timeout_seconds_per_process": timeout,
        "batch_size": batch_size, "build": [], "cases": [],
        "shooting": {"status": "not_run"},
    }
    env = dict(os.environ)
    status, output = run_lean([lean, "--version"], timeout, env)
    report["lean_version"] = output
    if status != "completed":
        report["build"].append({"module": "Lean", "status": status})
        return report
    with tempfile.TemporaryDirectory(prefix="chua-lean-endpoints-") as temp:
        path = Path(temp)
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temp, env.get("LEAN_PATH"))))
        modules = (*MODULES, "DyadicShootingJacobian") if check_jacobian else MODULES
        for module in modules:
            status, output = run_lean([
                lean, f"--root={SOURCE}", "-o", str(path / f"{module}.olean"),
                str(SOURCE / f"{module}.lean"),
            ], timeout, env)
            item = {"module": module, "status": status}
            if status != "completed":
                item["diagnostics"] = output
            report["build"].append(item)
            if status != "completed":
                return report
        for start in range(0, len(corpus), batch_size):
            batch = corpus[start:start + batch_size]
            payload = path / "cases.txt"
            payload.write_text("\n".join(" ".join(map(str, [
                len(matrix), degree, *scale_counts(matrix, time), time.lo, time.hi,
                *endpoints(matrix),
            ])) for _, matrix, time, degree in batch) + "\n")
            status, output = run_lean([lean, "--run", str(SOURCE / "ReplayMatrixExp.lean"),
                                       str(payload)], timeout, env)
            if status != "completed":
                report["cases"].extend({"case": name, "status": status, "diagnostics": output}
                                       for name, *_ in batch)
                continue
            try:
                rows = [list(map(int, row.split())) for row in output.splitlines()]
                if len(rows) != len(batch):
                    raise ValueError("unexpected result count")
            except ValueError as error:
                report["cases"].extend({"case": name, "status": "failed", "diagnostics": str(error)}
                                       for name, *_ in batch)
                continue
            for (name, matrix, time, degree), actual in zip(batch, rows, strict=True):
                expected = endpoints(matrix_exp(matrix, time, degree))
                item = {"case": name, "status": "matched", "endpoints": len(expected)}
                if actual != expected:
                    item.update(status="mismatch", lean=actual, python=expected)
                report["cases"].append(item)
        report["shooting"] = verify_shooting(lean, path, timeout, env)
        if check_jacobian:
            report["jacobian"] = verify_jacobian(
                lean, path, timeout, env, report["shooting"].get("defect_numerator")
            )
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--timeout", type=int, default=35)
    parser.add_argument("--batch-size", type=int, default=4)
    parser.add_argument("--jacobian", action="store_true",
                        help="also compare the Figure 6 box Jacobian and contraction bound")
    args = parser.parse_args()
    if args.timeout <= 0 or args.batch_size <= 0:
        parser.error("--timeout and --batch-size must be positive")
    report = verify(args.lean, args.timeout, args.batch_size, args.jacobian)
    print(json.dumps(report, indent=2))
    return 0 if (report["shooting"]["status"] == "matched"
                 and (not args.jacobian or report.get("jacobian", {}).get("contraction_inclusion"))
                 and len(report["cases"]) == report["cases_expected"] and all(
        item["status"] == "matched" for item in report["cases"]
    )) else 1


if __name__ == "__main__":
    raise SystemExit(main())

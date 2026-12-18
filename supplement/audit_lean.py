#!/usr/bin/env python3
"""Compile the Lean statements in a temporary directory with Mathlib available."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


SOURCE = Path(__file__).resolve().parent
MODULES = (
    "Safety",
    "Shooting",
    "Equilibria",
    "Dyadic",
    "MatrixExpBounds",
    "DyadicMatrixExp",
    "ScaledMatrixExp",
    "CenteredMatrixExp",
    "TabulatedMatrixExp",
    "ScaleTermination",
    "DyadicReciprocal",
    "DyadicShooting",
    "DyadicShootingJacobian",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def verify(lean, timeout):
    env = dict(os.environ)
    version = subprocess.check_output(
        [lean, "--version"], text=True, timeout=timeout
    ).strip()
    results = []
    with tempfile.TemporaryDirectory(prefix="chua-lean-replay-") as directory:
        env["LEAN_PATH"] = os.pathsep.join(
            filter(None, [directory, env.get("LEAN_PATH")])
        )
        for module in MODULES:
            check = {"module": module}
            try:
                run = subprocess.run(
                    [
                        lean,
                        f"--root={SOURCE}",
                        "-o",
                        str(Path(directory) / f"{module}.olean"),
                        str(SOURCE / f"{module}.lean"),
                    ],
                    cwd=SOURCE,
                    env=env,
                    timeout=timeout,
                    capture_output=True,
                    text=True,
                    check=False,
                )
            except subprocess.TimeoutExpired:
                check["status"] = "timed_out"
            else:
                diagnostics = run.stdout + run.stderr
                used = {
                    axiom.strip()
                    for axioms in re.findall(
                        r"depends on axioms: \[([^]]*)\]", diagnostics
                    )
                    for axiom in axioms.split(",")
                    if axiom.strip()
                }
                if run.returncode != 0:
                    check.update(status="build_failed", diagnostics=diagnostics)
                elif used - AXIOMS or "declaration uses 'sorry'" in diagnostics:
                    check.update(status="unexpected_axioms", diagnostics=diagnostics)
                else:
                    check.update(status="verified", axioms=sorted(used))
            results.append(check)
            if check["status"] != "verified":
                break
    return {
        "lean_version": version,
        "timeout_seconds_per_module": timeout,
        "modules_expected": len(MODULES),
        "checks": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--timeout", type=int, default=90)
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    result = verify(args.lean, args.timeout)
    print(json.dumps(result, indent=2))
    return 0 if all(row["status"] == "verified" for row in result["checks"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())

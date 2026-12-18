#!/usr/bin/env python3
"""Replay the bounded checks for the paper with Python's standard library."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


SOURCE = Path(__file__).resolve().parent
CHECKS = {
    "periodic": ("certify_orbit.py", "periodic_certificate.json"),
    "flip": ("certify_flip.py", "flip_certificate.json"),
    "primary_stability": (
        "certify_primary_stability.py",
        "primary_stability_certificate.json",
    ),
    "doubled": ("certify_doubled_branch.py", "doubled_certificate.json"),
    "second_return": ("check_second_return.py", "second_return_certificate.json"),
    "boundary_sensitivity": (
        "certify_boundary_sensitivity.py",
        "boundary_sensitivity_certificate.json",
    ),
    "primary_local_branches": (
        "certify_primary_branch.py",
        "primary_branch_certificate.json",
    ),
    "representative_gains": ("gain_pilot.py", "gain_pilot.json"),
    "equilibria": ("certify_equilibria.py", "equilibrium_certificate.json"),
    "orbit_observables": ("certify_orbit_observables.py", "orbit_observables_certificate.json"),
    "boundary_interval": (
        "certify_boundary_interval.py", "boundary_interval_certificate.json"
    ),
    "robust_gain": ("certify_robust_gain.py", "robust_gain_certificate.json"),
    "robust_gain_rectangle": (
        "certify_robust_gain.py", "--gain-width-bits", "30",
        "robust_gain_rectangle_n30.json",
    ),
    "figure6_trap": ("certify_figure6_trap.py", "figure6_trap_certificate.json"),
    "figure6_trap_small": (
        "certify_figure6_trap.py", "--return-radius-bits", "29",
        "figure6_trap_certificate_2neg33.json",
    ),
    "doubled_extension_critical": (
        "certify_doubled_extension.py", "critical", "doubled_extension_critical.json"
    ),
    "doubled_extension_upper": (
        "certify_doubled_extension.py", "upper", "doubled_extension_upper.json"
    ),
}
CONTINUATION = {
    "continuation_figure6": ("figure6", "figure6"),
    "continuation_critical": ("critical", "critical"),
    "continuation_representative": ("representative", "15.3"),
}


def check_spec(name):
    if name in CHECKS:
        *invocation, saved = CHECKS[name]
        return invocation, saved, json.loads((SOURCE / saved).read_text())
    stem, anchor = CONTINUATION[name]
    saved = f"continuation/{stem}.json"
    data = json.loads((SOURCE / saved).read_text())
    intervals = sorted((Fraction(a), Fraction(b)) for a, b in data["intervals"])
    expected = {
        "range": [str(intervals[0][0]), str(intervals[-1][1])],
        "intervals": len(intervals),
        "included_anchors": [anchor],
        "contraction_upper": data["contraction_upper"],
        "guard_cells": data["guard_cells"],
    }
    return ["continuation.py", "verify", "--partial", saved], saved, expected


def replay(name, directory, timeout):
    invocation, reference, expected = check_spec(name)
    info = {"name": name, "command": invocation, "reference": reference}
    started = time.monotonic()
    try:
        process = subprocess.run(
            [sys.executable, "-B", "-S", *invocation],
            cwd=directory,
            capture_output=True,
            encoding="utf-8",
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        info["status"] = "timed_out"
    else:
        if process.returncode:
            info.update(
                status="verification_failed",
                returncode=process.returncode,
                diagnostics=process.stderr,
            )
        else:
            try:
                result = json.loads(process.stdout)
            except json.JSONDecodeError:
                info.update(status="invalid_output", diagnostics=process.stdout)
            else:
                if result == expected:
                    info.update(status="verified", result=result)
                else:
                    info.update(
                        status="output_mismatch", expected=expected, result=result
                    )
    info["elapsed_seconds"] = round(time.monotonic() - started, 3)
    return info


def main():
    if sys.version_info < (3, 10):
        raise SystemExit("Python 3.10 or later is required")
    case_names = [*CHECKS, *CONTINUATION]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timeout", type=float, default=60, help="seconds per check")
    parser.add_argument(
        "--case", action="append", choices=case_names, help="repeat to select checks"
    )
    args = parser.parse_args()
    if not 0 < args.timeout < float("inf"):
        parser.error("--timeout must be positive and finite")
    cases = args.case if args.case is not None else case_names
    with tempfile.TemporaryDirectory(prefix="chua-replay-") as directory:
        # The orbit script emits a certificate alongside its inputs. Replay
        # in a copy so the file being compared is the checked-in reference.
        work = Path(directory) / "supplement"
        shutil.copytree(
            SOURCE, work, ignore=shutil.ignore_patterns("__pycache__", "*.pyc")
        )
        results = [replay(name, work, args.timeout) for name in cases]
    totals = {}
    for item in results:
        totals[item["status"]] = totals.get(item["status"], 0) + 1
    print(
        json.dumps(
            {
                "python_version": sys.version.split()[0],
                "timeout_seconds_per_check": args.timeout,
                "totals": totals,
                "checks": results,
            },
            indent=2,
        )
    )
    return 0 if totals.get("verified") == len(cases) else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Replay the trap and run a bounded exact-initial-point transient check."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys


SOURCE = Path(__file__).resolve().parent


def check_terminal(result, trap):
    if result["last_guard"] != "section" or result["endpoint_scaled"][1] != [0, 0]:
        raise ArithmeticError("the certified terminal state is off the section")
    if Q(result["verified_time"][1]) > 2000:
        raise ArithmeticError("the certified terminal time exceeds 2000")
    unit, remainder = divmod(1 << result["precision_bits"], trap["scale"])
    if remainder:
        raise ArithmeticError("cannot compare the endpoint and the trap in the same scale")
    radius = trap["trap_radius_scale"] * unit
    for axis in (0, 2):
        c = trap["section_center_scaled"][axis] * unit
        lo, hi = result["endpoint_scaled"][axis]
        if not c-radius < lo <= hi < c+radius:
            raise ArithmeticError("the certified terminal state is outside the trap")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=2048)
    parser.add_argument("--degree", type=int, default=242)
    parser.add_argument("--max-events", type=int, default=1200)
    parser.add_argument("--timeout", type=int, default=3300)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.timeout <= 30:
        parser.error("timeout must exceed the 30-second margin for writing results")
    output = args.output.resolve()
    trace = output.with_name(output.stem + "-events.json")
    trap = json.loads((SOURCE / "figure6_trap_certificate.json").read_text())
    replay = subprocess.run(
        [sys.executable, "-B", "-S", "certify_figure6_trap.py"], cwd=SOURCE,
        check=True, capture_output=True, encoding="utf-8", timeout=30,
    )
    if json.loads(replay.stdout) != trap:
        raise ArithmeticError("the stored trap certificate did not reproduce")
    command = [
        "certify_figure6_transient.py", "--adaptive-proposal",
        "--bits", str(args.bits), "--degree", str(args.degree),
        "--max-events", str(args.max_events), "--physical-time", "2000",
        "--wall-seconds", str(args.timeout - 30), "--save-events", str(trace),
    ]
    try:
        process = subprocess.run(
            [sys.executable, "-B", *command], cwd=SOURCE, check=False,
            capture_output=True, encoding="utf-8", timeout=args.timeout,
        )
    except subprocess.TimeoutExpired:
        result = {"status": "timed_out"}
    else:
        if process.returncode:
            result = {
                "status": "verification_failed",
                "returncode": process.returncode,
                "diagnostic": process.stderr,
            }
        else:
            result = json.loads(process.stdout)
            if result["status"] == "entered_trap":
                check_terminal(result, trap)
    result.update({
        "hard_timeout_seconds": args.timeout,
        "invocation": command,
        "counterexample_found": False if result["status"] == "entered_trap" else None,
    })
    content = json.dumps(result, indent=2) + "\n"
    output.write_text(content)
    print(content, end="")
    return 0 if result["status"] == "entered_trap" else 2


if __name__ == "__main__":
    sys.exit(main())

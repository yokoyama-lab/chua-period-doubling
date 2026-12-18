#!/usr/bin/env python3
"""Join the local spectrum or period-derivative reports into one branch claim."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction as Q
from pathlib import Path


ROOT = Path(__file__).resolve().parent
BRANCH = ROOT / "primary_full_certificate.json"


def aggregate(paths, branch_path):
    branch_bytes = branch_path.read_bytes()
    branch = json.loads(branch_bytes)
    if branch["status"] != "complete":
        raise ValueError("incomplete source branch")
    digest = hashlib.sha256(branch_bytes).hexdigest()
    count_by_chunk = {
        row["chunk"]: row["summary"]["intervals"] for row in branch["chunks"]
    }
    reports = []
    for path in paths:
        report = json.loads(path.read_text())
        if (
            report["branch_certificate_sha256"] != digest
            or not report["full_partition"]
        ):
            raise ValueError(f"{path}: different source branch or incomplete partition")
        first, last = report["chunks_requested"]
        left, right = Q(first, 40), Q(last, 40)
        if list(map(Q, report["range"])) != [left, right]:
            raise ValueError(f"{path}: report range does not match requested chunks")
        position = left
        for leaf in report["pieces"]:
            a, b = map(Q, leaf["range"])
            if a != position or b <= a:
                raise ValueError(f"{path}: gap, overlap or reversed cell")
            position = b
        if position != right or report["candidate_slabs_executed"] != sum(
            count_by_chunk[i] for i in range(first, last)
        ):
            raise ValueError(f"{path}: incomplete slab coverage")
        reports.append(report)

    reports.sort(key=lambda x: x["chunks_requested"])
    mode = reports[0]["quantity"]
    window = list(map(Q, reports[0]["critical_window"]))
    position = min(count_by_chunk)
    output = {
        "quantity": mode,
        "range": branch["range"],
        "source_branch_sha256": digest,
        "candidate_slabs_executed": branch["replayed_intervals"],
    }
    pieces = []
    for report in reports:
        first, last = report["chunks_requested"]
        if first != position or not first < last or report["quantity"] != mode:
            raise ValueError("overlap, gap or incompatible quantity in reports")
        if list(map(Q, report["critical_window"])) != window:
            raise ValueError("critical windows differ between reports")
        position = last
        pieces.extend(report["pieces"])
    if position != max(count_by_chunk) + 1:
        raise ValueError("reports do not cover the branch")
    output["pieces_executed"] = len(pieces)

    counterexamples = [x for x in pieces if x["status"] == "counterexample"]
    unresolved = [x for x in pieces if x["status"] == "unresolved"]
    output["counterexamples"] = counterexamples
    output["unresolved"] = unresolved
    output["status"] = (
        "counterexample"
        if counterexamples
        else "unresolved"
        if unresolved
        else "complete"
    )
    if output["status"] != "complete":
        return output

    if mode == "period":
        sizes = [list(map(Q, item["T_prime"])) for item in pieces]
        if any(item["status"] != "complete" for item in pieces) or any(
            a <= 0 or a > b for a, b in sizes
        ):
            raise ValueError("invalid period-slope inequality")
        output["T_prime"] = [
            str(min(row[0] for row in sizes)),
            str(max(row[1] for row in sizes)),
        ]
        return output

    if mode != "spectrum":
        raise ValueError(f"unknown mode {mode}")
    positive, negative, critical = [], [], []
    cursor = window[0]
    for piece in pieces:
        left, right = map(Q, piece["range"])
        low, high = map(Q, piece["det"])
        if not 0 < low <= high < 1:
            raise ValueError("invalid determinant enclosure")
        if piece["status"] == "critical":
            a, b = map(Q, piece["G_prime"])
            if left != cursor or right > window[1] or a > b or b >= 0:
                raise ValueError("invalid critical-window inequality")
            cursor = right
            critical.append((a, b))
            continue
        if piece["status"] != "complete":
            raise ValueError("invalid successful spectrum leaf")
        a, b = map(Q, piece["G"])
        if a > b:
            raise ValueError("invalid characteristic enclosure")
        if right <= window[0] and a > 0:
            positive.append(a)
        elif left >= window[1] and b < 0:
            negative.append(-b)
        else:
            raise ValueError("expected sign is not certified")
    if cursor != window[1] or not positive or not negative:
        raise ValueError("one of the critical or sign regions is missing")
    output.update(
        critical_window=list(map(str, window)),
        G_prime=[str(min(a for a, _ in critical)), str(max(b for _, b in critical))],
        left_G_lower=str(min(positive)),
        right_minus_G_lower=str(min(negative)),
    )
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", nargs="+", type=Path)
    parser.add_argument("--branch-certificate", type=Path, default=BRANCH)
    args = parser.parse_args()
    output = aggregate(args.reports, args.branch_certificate)
    print(json.dumps(output, indent=2))
    sys.exit(output["status"] != "complete")


if __name__ == "__main__":
    main()

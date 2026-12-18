#!/usr/bin/env python3
"""Check coverage and provenance of independently replayed primary-branch chunks."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path


CHUNKS = range(600, 612)
ANCHORS = {600: {"figure6"}, 611: {"critical", "15.3"}}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def candidate(path, index):
    data = json.loads(path.read_text())
    left, right = Fraction(index, 40), Fraction(index + 1, 40)
    cells = [tuple(map(Fraction, cell)) for cell in data["intervals"]]
    if not cells or cells[0][0] != left or cells[-1][-1] != right:
        raise ValueError(f"{path}: wrong coverage")
    if any(a >= b for a, b in cells) or any(
        b != c for (_, b), (c, _) in zip(cells, cells[1:])
    ):
        raise ValueError(f"{path}: noncontiguous cells")
    nodes = {Fraction(gain): row for gain, row in data["nodes"].items()}
    grid = {a + (b - a) * Fraction(j, 4) for a, b in cells for j in range(5)}
    if len(nodes) != len(data["nodes"]) or nodes.keys() != grid:
        raise ValueError(f"{path}: incompatible predictor grid")
    if any(
        len(row) != 44 or any(type(x) is not int for x in row) for row in nodes.values()
    ):
        raise ValueError(f"{path}: invalid predictor coordinates")
    return nodes[left], nodes[right], len(cells)


def checked_summary(path, index, expected_cells):
    data = json.loads(path.read_text())
    if list(map(Fraction, data["range"])) != [
        Fraction(index, 40),
        Fraction(index + 1, 40),
    ]:
        raise ValueError(f"{path}: wrong replay range")
    if type(data["intervals"]) is not int or data["intervals"] != expected_cells:
        raise ValueError(f"{path}: wrong number of replayed cells")
    anchors = data["included_anchors"]
    if sorted(anchors) != sorted(ANCHORS.get(index, set())):
        raise ValueError(f"{path}: wrong confirmed anchors")
    contraction = Fraction(data["contraction_upper"])
    if not 0 <= contraction <= 1:
        raise ValueError(f"{path}: invalid contraction bound")
    count = data["guard_cells"]
    if type(count) is not int or count < 11 * expected_cells:
        raise ValueError(f"{path}: invalid number of guard cells")
    return data


def collect(expected, results):
    chunks = []
    previous = None
    for index in CHUNKS:
        name = f"chunk-{index}"
        source = expected / f"{name}.json"
        left, right, cells = candidate(source, index)
        if previous is not None and left != previous:
            raise ValueError(f"{source}: shared endpoint centers differ")
        previous = right
        entry = {
            "chunk": index,
            "candidate_sha256": digest(source),
            "candidate_intervals": cells,
        }
        chunks.append(entry)
        result = results / name
        status_file = result.with_suffix(".exit")
        if not status_file.is_file():
            entry["status"] = "not_reported"
            continue
        try:
            code = int(status_file.read_text().strip())
            entry["exit_code"] = code
            if code == 124:
                entry["status"] = "timed_out"
                continue
            if code != 0:
                if code > 128 or code < 0:
                    entry["status"] = "interrupted"
                elif code in (125, 126, 127):
                    entry["status"] = "execution_failed"
                else:
                    entry["status"] = "verification_failed"
                continue
            remote = result.with_suffix(".json")
            stamp = result.with_suffix(".sha256")
            if remote.is_file():
                actual = digest(remote)
            else:
                actual, *_ = stamp.read_text().strip().split()
            if entry["candidate_sha256"] != actual:
                raise ValueError(f"{result}: replayed candidate SHA-256 differs")
            summary_file = result.with_suffix(".summary")
            summary = checked_summary(summary_file, index, cells)
            entry.update(
                status="complete", summary=summary, summary_sha256=digest(summary_file)
            )
        except (OSError, ValueError, KeyError, TypeError, ZeroDivisionError) as exc:
            entry.update(status="evidence_rejected", detail=str(exc))

    complete = all(entry["status"] == "complete" for entry in chunks)
    return {
        "status": "complete" if complete else "incomplete",
        "range": [str(Fraction(CHUNKS.start, 40)), str(Fraction(CHUNKS.stop, 40))],
        "candidate_intervals": sum(entry["candidate_intervals"] for entry in chunks),
        "replayed_intervals": sum(
            entry["summary"]["intervals"]
            for entry in chunks
            if entry["status"] == "complete"
        ),
        "included_anchors": sorted(
            {
                anchor
                for entry in chunks
                if entry["status"] == "complete"
                for anchor in entry["summary"]["included_anchors"]
            }
        ),
        "counterexample_search": "not_performed",
        "chunks": chunks,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("expected_candidates", type=Path)
    parser.add_argument("results", type=Path)
    args = parser.parse_args()
    summary = collect(args.expected_candidates, args.results)
    print(json.dumps(summary, indent=2))
    sys.exit(summary["status"] != "complete")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Prepare floating shooting candidates without running interval verification."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

import continuation as cont
from gain_pilot import shooting_root


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--first", type=int, default=600)
    parser.add_argument("--last", type=int, default=612)
    parser.add_argument("--slabs", type=int, default=32)
    args = parser.parse_args()
    if not 600 <= args.first < args.last <= 612 or args.slabs <= 0:
        parser.error("expected 600 <= first < last <= 612 and positive slabs")
    joins = {Fraction(k): v for k, v in json.loads(cont.JOIN_DATA.read_text()).items()}
    args.output.mkdir(parents=True, exist_ok=True)
    for index in range(args.first, args.last):
        start = Fraction(index, 40)
        step = Fraction(1, 40 * args.slabs)
        gains = [start + step * Fraction(j, 4) for j in range(4 * args.slabs + 1)]
        guess = None
        nodes = {}
        for gain in gains:
            if gain in joins:
                vector = joins[gain]
            else:
                root, _ = shooting_root(gain, guess)
                vector = cont.quantize(root)
            nodes[str(gain)] = vector
            guess = list(map(float, cont.vector(vector)))
        result = {
            "intervals": [[str(a), str(b)] for a, b in zip(gains[::4], gains[4::4])],
            "nodes": nodes,
        }
        target = args.output / f"chunk-{index}.json"
        temporary = target.with_suffix(".tmp")
        temporary.write_text(json.dumps(result, separators=(",", ":")) + "\n")
        temporary.replace(target)
        print(f"{target}: {args.slabs} candidate slabs", flush=True)


if __name__ == "__main__":
    main()

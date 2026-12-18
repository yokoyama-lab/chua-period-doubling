"""Numerical coordinates for the diagram, separate from interval proofs."""

import csv
import json
import sys
from fractions import Fraction as Q

import numpy as np

import certify_flip as flip
import certify_orbit as orbit
from continuation import DATA_SCALE
from gain_pilot import DATA, shooting_root


def main():
    data = json.loads(flip.INPUT.read_text())
    root = data["center"]
    star, x_star = (float(Q(root[i], data["scale"])) for i in (-1, 0))
    nodes = {}
    for path in sorted((DATA.parent / "continuation/full").glob("chunk-*.json")):
        for gain, row in json.loads(path.read_text())["nodes"].items():
            if nodes.setdefault(Q(gain), row[0]) != row[0]:
                raise ValueError("inconsistent shared point")
    if min(nodes) != 15 or max(nodes) != Q("15.3"):
        raise ValueError("missing endpoint")
    primary = [(float(g), x / DATA_SCALE) for g, x in sorted(nodes.items())]
    candidate = json.loads(DATA.read_text())["candidates"][2]
    state = np.array(candidate["center"], dtype=float) / float(candidate["scale"])
    doubled = []
    for i in range(32, 0, -1):
        gain = star + (15.3 - star) * (i / 32)**2
        state, _ = shooting_root(Q(gain), state, orbit.SEGMENTS * 2)
        lo, hi = sorted((state[0], state[flip.N]))
        if hi - lo < 1e-6:
            raise ArithmeticError("collapsed solution")
        doubled.append((gain, lo, hi))

    # Blocks: primary attracting side, primary unstable side, doubled pair.
    out = csv.writer(sys.stdout, lineterminator="\n")
    for g, x in primary:
        if g < star:
            out.writerow((g, x))
    out.writerow((star, x_star))
    print("\n")
    out.writerow((star, x_star))
    for g, x in primary:
        if g > star:
            out.writerow((g, x))
    print("\n")
    out.writerow((star, x_star, x_star))
    out.writerows(reversed(doubled))


if __name__ == "__main__":
    main()

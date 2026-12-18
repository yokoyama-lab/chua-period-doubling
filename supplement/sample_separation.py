#!/usr/bin/env python3
"""Sample the doubled shooting solution for the section-separation figure."""

import csv
import json
import sys
from fractions import Fraction

import numpy as np

import certify_flip as flip
import certify_orbit as orbit
from gain_pilot import DATA, shooting_root


def main():
    critical = json.loads(flip.INPUT.read_text())
    critical_gain = float(Fraction(critical["center"][-1], critical["scale"]))
    data = json.loads(DATA.read_text())["candidates"][2]
    state = np.asarray(data["center"], dtype=float) / float(data["scale"])
    first = [0, 2]
    second = [flip.N, flip.N + 2]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("gain_offset", "separation", "scaled_separation"))
    for i in range(34):
        offset = (15.3 - critical_gain) * 0.8**i
        state, _ = shooting_root(
            Fraction(critical_gain + offset), state, orbit.SEGMENTS * 2
        )
        separation = np.linalg.norm(state[first] - state[second])
        scaled = separation / np.sqrt(offset)
        if scaled < 0.005:
            raise ArithmeticError(
                "the proposed solution collapsed to the primary branch"
            )
        writer.writerow(f"{value:.12g}" for value in (offset, separation, scaled))


if __name__ == "__main__":
    main()

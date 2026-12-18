#!/usr/bin/env python3
"""Enclose the active time fraction and minimum safety margin of two cycles."""

import json
from fractions import Fraction as Q

import certify_orbit as orbit
from dyadic import ONE, SCALE, ZERO, Interval, dot, matvec, matrix_exp, point


TARGET = point(Q(1, 10**7)).lo
MAX_DEPTH = 18


def bounds(value):
    return [orbit.decimal_bound(value.lo, False), orbit.upper(value.hi)]


def minimum_margin(box, gain, segments):
    """Cover each inactive segment by centered time intervals or monotone pieces."""
    boundary = point(orbit.BOUNDARY)
    endpoints = [box[4*j + 2] - boundary for j in range(len(segments))]
    upper = min(endpoint.hi for endpoint in endpoints)
    segment_lowers = []
    stopped_cells = []
    for j, (diode, active, _) in enumerate(segments):
        i = 4*j
        left, right = endpoints[j], endpoints[(j + 1) % len(segments)]
        if active:
            # h(t) = h(0) exp(-gain*t), with both gain and h(0) positive.
            if left.lo <= 0:
                raise ArithmeticError(f"positive margin at active entry not proved on segment {j + 1}")
            segment_lowers.append(right.lo)
            stopped_cells.append(1)
            continue
        duration = box[i+3]
        initial = box[i:i+3] + [ONE]
        matrix = [[point(entry) for entry in row] for row in orbit.field(diode, False, gain)]
        z_rate = matrix[2]
        cells = 0
        lower_bounds = []
        todo = [(0, SCALE, 0, left, right)]
        while todo:
            a, b, depth, h_a, h_b = todo.pop()
            middle = (a + b) // 2
            reference = matvec(matrix_exp(matrix, duration * Interval(middle, middle)), initial)
            h_middle = reference[2] - boundary
            upper = min(upper, h_middle.hi)
            shift = duration * Interval(a - middle, b - middle)
            state = matvec(matrix_exp(matrix, shift), reference)
            speed = dot(z_rate, state)
            if speed.lo >= 0:
                lower_bounds.append(h_a.lo)
            elif speed.hi <= 0:
                lower_bounds.append(h_b.lo)
            else:
                # The mean value theorem encloses h via the same midpoint and
                # an enclosure of h'(t) over the entire time cell.
                lower = (h_middle + shift * speed).lo
                if lower >= upper - TARGET:
                    lower_bounds.append(lower)
                elif depth == MAX_DEPTH:
                    raise ArithmeticError(f"margin target not proved on segment {j + 1}, cell {a}:{b}")
                else:
                    todo.append((middle, b, depth+1, h_middle, h_b))
                    todo.append((a, middle, depth+1, h_a, h_middle))
                    continue
            cells += 1
        segment_lowers.append(min(lower_bounds))
        stopped_cells.append(cells)
    lower = min(segment_lowers)
    if lower <= 0 or upper < lower or upper - lower > TARGET:
        raise ArithmeticError("positive minimum margin at the target width not proved")
    candidates = [j for j, lower in enumerate(segment_lowers, 1) if lower <= upper]
    return Interval(lower, upper), stopped_cells, candidates


def check_cycle(gain, data, segments, radius_bits):
    box, _, _, _ = orbit.check_shooting(data, gain, segments, radius_bits=radius_bits)
    orbit.check_guards(box, gain, segments)
    active_segments = [j for j, (_, active, _) in enumerate(segments) if active]
    if len(active_segments) == 2:
        first, second = (4*j for j in active_segments)
        differences = [box[first+k] - box[second+k] for k in range(3)]
        if all(value.lo <= 0 <= value.hi for value in differences):
            raise ArithmeticError("distinct activation states not proved for the doubled orbit")
    active_time = sum((box[4*j+3] for j in active_segments), ZERO)
    period = sum(box[3::4], ZERO)
    margin, cells, candidates = minimum_margin(box, gain, segments)
    return {
        "gain": str(gain),
        "segments": len(segments),
        "active_segments": [j + 1 for j in active_segments],
        "period": bounds(period),
        "active_time": bounds(active_time),
        "active_time_fraction": bounds(active_time * period.reciprocal()),
        "minimum_safety_margin": bounds(margin),
        "minimum_margin_candidate_segments": candidates,
        "margin_cover_cells": cells,
    }


def main():
    figure_6 = json.loads(orbit.INPUT.read_text())
    gain_data = json.loads((orbit.OUTPUT / "gain_data.json").read_text())
    cycles = [
        check_cycle(Q(15), figure_6, orbit.SEGMENTS, 28),
        check_cycle(Q(153, 10), gain_data["candidates"][2], orbit.SEGMENTS * 2, 40),
    ]
    print(json.dumps({
        "safety_boundary": str(orbit.BOUNDARY),
        "normalized_time_range_per_segment": [0, 1],
        "minimum_margin_target_interval_width": "0.0000001",
        "maximum_subdivision_depth": MAX_DEPTH,
        "status": "verified",
        "cycles": cycles,
    }, indent=2))


if __name__ == "__main__":
    main()

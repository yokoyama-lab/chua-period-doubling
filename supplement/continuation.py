#!/usr/bin/env python3
"""Validate a parameterized shooting branch with Taylor enclosures."""

import argparse
import json
import sys
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
from pathlib import Path

import certify_flip as flip
import certify_orbit as orbit
from dyadic import Interval, ONE, SCALE, ZERO, identity, matrix_exp, point


UNIT = Interval(-SCALE, SCALE)
SQUARE = Interval(0, SCALE)
START, END = Q(15), Q(153, 10)
JOIN_DATA = Path(__file__).with_name("continuation_joins.json")
DATA_SCALE = 2**52


DEGREE = 4
POWERS = tuple(UNIT if i % 2 else SQUARE for i in range(2 * DEGREE + 1))
ZEROS = (ZERO,) * DEGREE


@dataclass(frozen=True, slots=True)
class Model:
    """Polynomial enclosure with an interval remainder on [-1, 1]."""

    a: Interval
    coefficients: tuple[Interval, ...] = ZEROS
    error: Interval = ZERO

    def __add__(self, other):
        return Model(
            self.a + other.a,
            tuple(
                a + b
                for a, b in zip(self.coefficients, other.coefficients, strict=True)
            ),
            self.error + other.error,
        )

    def __neg__(self):
        return self.scale(-ONE)

    def __sub__(self, other):
        return self + -other

    def constant(self):
        return self.coefficients == ZEROS and self.error == ZERO

    def poly(self):
        return self.a + sum(
            (x * POWERS[i] for i, x in enumerate(self.coefficients, 1) if x != ZERO),
            ZERO,
        )

    def hull(self):
        return self.poly() + self.error

    def scale(self, factor):
        if factor == ZERO:
            return MZERO
        if factor == ONE:
            return self
        return Model(
            self.a * factor,
            tuple(x * factor if x != ZERO else ZERO for x in self.coefficients),
            self.error * factor if self.error != ZERO else ZERO,
        )

    def __mul__(self, other):
        if self.constant():
            return other.scale(self.a)
        if other.constant():
            return self.scale(other.a)
        coefficients = [ZERO] * (2 * DEGREE + 1)
        for i, a in enumerate((self.a,) + self.coefficients):
            if a != ZERO:
                for j, b in enumerate((other.a,) + other.coefficients):
                    if b != ZERO:
                        coefficients[i + j] = coefficients[i + j] + a * b
        remainder = sum(
            (
                coefficients[i] * POWERS[i]
                for i in range(DEGREE + 1, 2 * DEGREE + 1)
                if coefficients[i] != ZERO
            ),
            ZERO,
        )
        if self.error != ZERO:
            remainder = remainder + self.error * other.hull()
        if other.error != ZERO:
            remainder = remainder + self.poly() * other.error
        return Model(coefficients[0], tuple(coefficients[1 : DEGREE + 1]), remainder)


MZERO, MONE = Model(ZERO), Model(ONE)


def dot(x, y):
    return sum(
        (a * b for a, b in zip(x, y, strict=True) if a != MZERO and b != MZERO), MZERO
    )


def matvec(a, b):
    return [dot(row, b) for row in a]


def matmul(a, b):
    columns = list(zip(*b, strict=True))
    return [[dot(row, col) for col in columns] for row in a]


def exp_series(matrix):
    norm = max(sum(x.hull().abs_bound() for x in row) for row in matrix)
    scale_count = max(0, norm.bit_length() - (SCALE // 2).bit_length())
    while norm > (SCALE // 2) << scale_count:
        scale_count += 1
    if scale_count:
        factor = point(Q(1, 2**scale_count))
        matrix = [[x.scale(factor) for x in row] for row in matrix]
    # Entrywise tail <= 2 * norm**(degree+1) / (degree+1)! at norm <= 1/2.
    rho = Q(norm, SCALE << scale_count)
    degree = 1
    while 2 * rho ** (degree + 1) / factorial(degree + 1) > Q(1, 2**100):
        degree += 1
    tail = point(2 * rho ** (degree + 1) / factorial(degree + 1)).hi
    term = [[Model(x) for x in row] for row in identity(len(matrix))]
    total = term
    for n in range(1, degree + 1):
        term = [[x.scale(point(Q(1, n))) for x in row] for row in matmul(term, matrix)]
        total = [
            [x + y for x, y in zip(a, b, strict=True)]
            for a, b in zip(total, term, strict=True)
        ]
    total = [
        [Model(x.a, x.coefficients, x.error + Interval(-tail, tail)) for x in row]
        for row in total
    ]
    for _ in range(scale_count):
        total = matmul(total, total)
    return total


@lru_cache(maxsize=64)
def fixed_flow(matrix, time):
    return [[Model(x) for x in row] for row in matrix_exp(matrix, time, degree=20)]


def flow(matrix, duration):
    if all(x.constant() for row in matrix for x in row):
        base = fixed_flow(
            tuple(tuple(entry.a for entry in row) for row in matrix), duration.a
        )
        offset = Model(ZERO, duration.coefficients, duration.error)
        correction = exp_series([[entry * offset for entry in row] for row in matrix])
        return matmul(base, correction)
    return exp_series([[entry * duration for entry in row] for row in matrix])


def parameterized(base, at_one, gain):
    return [
        Model(point(x)) + gain.scale(point(y - x))
        for x, y in zip(base, at_one, strict=True)
    ]


def system(state, gain):
    n = len(state)
    residual = [MZERO] * n
    columns = [[] for _ in state]
    field_zero = orbit.guard_rows(Q(0))
    field_one = orbit.guard_rows(Q(1))
    for j, (diode, active, surface) in enumerate(orbit.SEGMENTS):
        i, k = 4 * j, (4 * j + 4) % n
        matrix = [
            parameterized(a, b, gain)
            for a, b in zip(
                orbit.field(diode, active, Q(0)),
                orbit.field(diode, active, Q(1)),
                strict=True,
            )
        ]
        guard = parameterized(field_zero[surface], field_one[surface], gain)
        transition = flow(matrix, state[i + 3])
        end = matvec(transition, state[i : i + 3] + [MONE])
        for c in range(3):
            residual[i + c] = end[c] - state[k + c]
        residual[i + 3] = dot(guard, state[k : k + 3] + [MONE])
        speed = matvec(matrix, end)
        for c in range(3):
            for coordinate in range(3):
                columns[i + coordinate].append((i + c, transition[c][coordinate]))
            columns[k + c] += [(i + c, -MONE), (i + 3, guard[c])]
            columns[i + 3].append((i + c, speed[c]))
    return residual, columns


def exact_centers(data):
    return [Q(x, data["scale"]) for x in data["center"]]


def from_samples(left, lefter, middle, righter, right):
    """Interpolate at -1, -1/2, 0, 1/2, 1 with exact rational coefficients."""
    result = []
    for a, quarter, m, three_quarters, b in zip(
        left, lefter, middle, righter, right, strict=True
    ):
        odd = (b - a) / 2
        cubic = (odd - (three_quarters - quarter)) * Q(4, 3)
        even = (b + a) / 2 - m
        quartic = (even - 4 * ((three_quarters + quarter) / 2 - m)) * Q(4, 3)
        result.append(
            Model(
                point(m),
                tuple(point(x) for x in (odd - cubic, even - quartic, cubic, quartic)),
            )
        )
    return result


def left_multiply(coefficients, entries):
    return sum(
        (
            value.scale(coefficients[i])
            for i, value in entries
            if coefficients[i] != ZERO and value != MZERO
        ),
        MZERO,
    )


def inverse_candidate(columns):
    """Floating Gaussian elimination used only to propose preconditioners."""
    n = len(columns)
    matrix = [[0.0] * n + [float(i == j) for j in range(n)] for i in range(n)]
    for j, column in enumerate(columns):
        for i, entry in column:
            matrix[i][j] += (entry.a.lo + entry.a.hi) / (2 * SCALE)
    for i in range(n):
        pivot = max(range(i, n), key=lambda j: abs(matrix[j][i]))
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        divisor = matrix[i][i]
        if not divisor:
            raise ArithmeticError("singular proposed center")
        row = [x / divisor for x in matrix[i]]
        matrix[i] = row
        for j, other in enumerate(matrix):
            if j != i and other[i]:
                factor = other[i]
                matrix[j] = [a - factor * b for a, b in zip(other, row, strict=True)]
    return [[point(x) for x in row[n:]] for row in matrix]


def validate(start, end, samples):
    gain = Model(point((start + end) / 2), (point((end - start) / 2),) + ZEROS[1:])
    predictors = from_samples(*samples)
    residual, columns = system(predictors, gain)
    inverse = inverse_candidate(columns)
    defect = max(
        left_multiply(row, list(enumerate(residual))).hull().abs_bound()
        for row in inverse
    )
    radius = max(2 * defect, SCALE // 2**26)
    error = Interval(-radius, radius)
    tube = [Model(x.a, x.coefficients, error) for x in predictors]
    _, columns = system(tube, gain)
    contraction = 0
    for i, row in enumerate(inverse):
        row_sum = sum(
            ((MONE if i == j else MZERO) - left_multiply(row, column))
            .hull()
            .abs_bound()
            for j, column in enumerate(columns)
        )
        contraction = max(contraction, row_sum)
    if defect * SCALE + contraction * radius >= radius * SCALE:
        raise ArithmeticError(
            "shooting tube does not contract (defect %.3g, radius %.3g, norm %.3g)"
            % (defect / SCALE, radius / SCALE, contraction / SCALE)
        )
    counts, _ = orbit.check_guard_enclosures(
        [entry.hull() for entry in tube],
        *guard_dynamics(start, end),
        degree=18,
        filter_concavity=True,
    )
    return radius, contraction, sum(counts)


def guard_dynamics(left, right):
    gain = Interval(point(left).lo, point(right).hi)
    matrices, _, guards = flip.dynamics(gain)
    return matrices, {name: row for name, (row, _) in guards.items()}


def sample_points(left, right):
    return [left + (right - left) * Q(k, 4) for k in range(5)]


def vector(raw):
    if len(raw) != flip.N or any(type(x) is not int for x in raw):
        raise ValueError("invalid shooting-center coordinates")
    return [Q(x, DATA_SCALE) for x in raw]


def sample_centers(left, right, nodes):
    raw = [nodes[k] for k in sample_points(left, right)]
    return [vector(x) for x in raw]


def quantize(payload):
    return [round(float(x) * DATA_SCALE) for x in payload]


def make_joins():
    from gain_pilot import shooting_root

    saved = exact_centers(json.loads(orbit.INPUT.read_text()))
    center = list(map(float, saved))
    result = {START: quantize(center)}
    grain = Q(1, 40)
    gain = START
    while gain < END:
        gain += grain
        center, _ = shooting_root(gain, center)
        result[gain] = quantize(center)
    JOIN_DATA.write_text(
        json.dumps({str(k): x for k, x in result.items()}, indent=2) + "\n"
    )


def propose(start, end):
    from gain_pilot import shooting_root

    nodes = {Q(k): v for k, v in json.loads(JOIN_DATA.read_text()).items()}
    leaves = []
    used = set()
    contractions = []
    guard_cells = 0

    def resolve(left, right, depth):
        nonlocal guard_cells
        if depth > 15:
            raise ArithmeticError(f"unable to validate gain interval {left} to {right}")
        mid = (left + right) / 2
        if right - left <= Q(1, 500):
            for k in sample_points(left, right):
                if k not in nodes:
                    nearest = min(nodes, key=lambda x: abs(k - x))
                    guess = list(map(float, vector(nodes[nearest])))
                    root, _ = shooting_root(k, guess)
                    nodes[k] = quantize(root)
            try:
                _, contraction, cells = validate(
                    left, right, sample_centers(left, right, nodes)
                )
            except ArithmeticError:
                pass
            else:
                used.update(sample_points(left, right))
                leaves.append([str(left), str(right)])
                contractions.append(contraction)
                guard_cells += cells
                if len(leaves) % 10 == 0:
                    print(
                        f"{len(leaves)} slabs validated through {float(right):.8f}",
                        file=sys.stderr,
                        flush=True,
                    )
                return
        resolve(left, mid, depth + 1)
        resolve(mid, right, depth + 1)

    resolve(start, end, 0)
    return {
        "intervals": leaves,
        "nodes": {str(k): nodes[k] for k in sorted(used)},
        "contraction_upper": orbit.upper(max(contractions)),
        "guard_cells": guard_cells,
    }


def value_at(model, s):
    result = ZERO
    for coefficient in reversed((model.a,) + model.coefficients):
        result = coefficient + s * result
    return result


def anchors():
    from gain_pilot import DATA as GAIN_DATA

    data = json.loads(orbit.INPUT.read_text())
    fig6, *_ = orbit.check_shooting(data)
    critical, *_ = flip.certify_zero(json.loads(flip.INPUT.read_text()))
    end_gain = Q(153, 10)
    end_data = json.loads(GAIN_DATA.read_text())["candidates"][1]
    end, *_ = orbit.check_shooting(end_data, end_gain)
    return {
        "figure6": (Q(15), fig6 + [point(15)]),
        "critical": (None, critical),
        "15.3": (end_gain, end + [point(end_gain)]),
    }


def attached(left, right, samples, radius, references):
    attached_names = set()
    for name, (exact_gain, box) in references.items():
        anchor_gain = box[-1]
        if exact_gain is not None:
            if not left <= exact_gain <= right:
                continue
        elif anchor_gain.lo < point(left).hi or anchor_gain.hi > point(right).lo:
            continue
        s = (anchor_gain - point((left + right) / 2)) * point(Q(2) / (right - left))
        prediction = [value_at(model, s) for model in from_samples(*samples)]
        if (
            max((x - y).abs_bound() for x, y in zip(prediction, box[:-1], strict=True))
            <= radius
        ):
            attached_names.add(name)
    return attached_names


def verify(paths, *, require_full=True):
    partition = []
    nodes = {}
    for path in paths:
        data = json.loads(Path(path).read_text())
        for key, value in data["nodes"].items():
            gain = Q(key)
            if gain in nodes and nodes[gain] != value:
                raise ValueError(f"different predictor endpoints at gain {key}")
            nodes[gain] = value
        partition.extend((Q(a), Q(b)) for a, b in data["intervals"])
    partition.sort()
    if not partition:
        raise ValueError("empty partition")
    if require_full and (partition[0][0], partition[-1][1]) != (START, END):
        raise ValueError("coverage must extend from the Figure 6 gain to 15.3")
    references = anchors()
    spread = set()
    previous = partition[0][0]
    contractions = []
    counts = 0
    for left, right in partition:
        if left != previous or left >= right:
            raise ValueError("invalid continuation partition")
        points = sample_centers(left, right, nodes)
        radius, contraction, cells = validate(left, right, points)
        contractions.append(contraction)
        counts += cells
        spread.update(attached(left, right, points, radius, references))
        previous = right
    if require_full and set(references) != spread:
        raise ArithmeticError(
            f"missing certified anchors {sorted(set(references) - spread)}"
        )
    print(
        json.dumps(
            {
                "range": [str(partition[0][0]), str(partition[-1][1])],
                "intervals": len(partition),
                "included_anchors": sorted(spread),
                "contraction_upper": orbit.upper(max(contractions)),
                "guard_cells": counts,
            },
            indent=2,
        )
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("prepare")
    candidate = commands.add_parser("propose")
    candidate.add_argument("start", type=Q)
    candidate.add_argument("end", type=Q)
    candidate.add_argument("output", type=Path)
    replay = commands.add_parser("verify")
    replay.add_argument("paths", nargs="+", type=Path)
    replay.add_argument("--partial", action="store_true")
    args = parser.parse_args()
    if args.command == "prepare":
        make_joins()
    elif args.command == "propose":
        if not START <= args.start < args.end <= END:
            raise ValueError("proposal lies outside the study range")
        data = propose(args.start, args.end)
        args.output.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    else:
        verify(args.paths, require_full=not args.partial)


if __name__ == "__main__":
    main()

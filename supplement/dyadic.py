"""Small outward-rounded interval arithmetic for the Chua shooting check."""

from dataclasses import dataclass
from fractions import Fraction
from math import factorial


SCALE = 2**192
EXP_DEGREE = 48


def ceildiv(numerator, denominator):
    return -(-numerator // denominator)


@dataclass(frozen=True, slots=True)
class Interval:
    lo: int
    hi: int

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        products = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return Interval(min(products) // SCALE, ceildiv(max(products), SCALE))

    def div_nat(self, n):
        return Interval(self.lo // n, ceildiv(self.hi, n))

    def reciprocal(self):
        if self.lo <= 0 <= self.hi:
            raise ArithmeticError("interval denominator contains zero")
        return Interval(SCALE**2 // self.hi, ceildiv(SCALE**2, self.lo))

    def abs_bound(self):
        return max(abs(self.lo), abs(self.hi))


def point(value):
    scaled = Fraction(value) * SCALE
    return Interval(scaled.numerator // scaled.denominator,
                    ceildiv(scaled.numerator, scaled.denominator))


ZERO, ONE = point(0), point(1)


def dot(a, b):
    result = ZERO
    for x, y in zip(a, b, strict=True):
        if x != ZERO and y != ZERO:
            result = result + x * y
    return result


def matmul(a, b):
    columns = tuple(zip(*b, strict=True))
    return [[dot(row, column) for column in columns] for row in a]


def matvec(a, b):
    return [dot(row, b) for row in a]


def identity(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def inf_norm(a):
    return max(sum(entry.abs_bound() for entry in row) for row in a)


def exp_series(a, degree=EXP_DEGREE):
    """Scale to norm <= 1/2, then bound the omitted Taylor terms."""
    squares = 0
    while inf_norm(a) > SCALE // 2:
        a = [[entry.div_nat(2) for entry in row] for row in a]
        squares += 1
    term = identity(len(a))
    total = identity(len(a))
    for k in range(1, degree + 1):
        term = [[entry.div_nat(k) for entry in row] for row in matmul(term, a)]
        total = [[x + y for x, y in zip(row, increment, strict=True)]
                 for row, increment in zip(total, term, strict=True)]
    first_omitted = degree + 1
    tail = ceildiv(2 * SCALE, 2**first_omitted * factorial(first_omitted))
    total = [[entry + Interval(-tail, tail) for entry in row] for row in total]
    for _ in range(squares):
        total = matmul(total, total)
    return total


def matrix_exp(a, time, degree=EXP_DEGREE):
    """Enclose exp(a * t) for all t in time by centering the scalar t."""
    center = (time.lo + time.hi) // 2
    base = exp_series([[entry * Interval(center, center) for entry in row] for row in a], degree)
    if time.lo == time.hi:
        return base
    offset = Interval(time.lo - center, time.hi - center)
    correction = exp_series([[entry * offset for entry in row] for row in a], degree)
    return matmul(base, correction)

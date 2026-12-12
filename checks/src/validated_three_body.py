"""Directed rounding on dyadic intervals for the example checks."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt


Rational = int | Fraction
PAIRS = ((0, 1), (0, 2), (1, 2))


def _rational(value: Rational) -> Fraction:
    if not isinstance(value, (int, Fraction)):
        raise TypeError("Use integers or fractions.Fraction, not floating point.")
    return Fraction(value)


def _ceil_div(numerator: int, denominator: int) -> int:
    return -((-numerator) // denominator)


@dataclass(frozen=True)
class Interval:
    """Closed interval [lo / 2**bits, hi / 2**bits]."""

    lo: int
    hi: int
    bits: int = 128

    def __post_init__(self) -> None:
        if not all(isinstance(x, int) for x in (self.lo, self.hi, self.bits)):
            raise TypeError("Dyadic endpoints and precision must be integers.")
        if self.bits < 8 or self.lo > self.hi:
            raise ValueError("Invalid interval or precision below 8 bits.")

    @classmethod
    def bounds(cls, low: Rational, high: Rational, bits: int = 128) -> Interval:
        low, high = _rational(low), _rational(high)
        if low > high:
            raise ValueError("Lower bound exceeds upper bound.")
        scale = 1 << bits
        return cls((low.numerator * scale) // low.denominator,
                   _ceil_div(high.numerator * scale, high.denominator), bits)

    @classmethod
    def point(cls, value: Rational, bits: int = 128) -> Interval:
        return cls.bounds(value, value, bits)

    @property
    def lower(self) -> Fraction:
        return Fraction(self.lo, 1 << self.bits)

    @property
    def upper(self) -> Fraction:
        return Fraction(self.hi, 1 << self.bits)

    @property
    def width(self) -> Fraction:
        return Fraction(self.hi - self.lo, 1 << self.bits)

    def contains(self, value: Rational) -> bool:
        value = _rational(value)
        return self.lower <= value <= self.upper

    def interior_contains(self, other: Interval) -> bool:
        self._check(other)
        return self.lo < other.lo and other.hi < self.hi

    def _check(self, other: Interval) -> None:
        if self.bits != other.bits:
            raise ValueError("Interval precisions do not match.")

    def __add__(self, other: Interval | Rational) -> Interval:
        if not isinstance(other, Interval):
            other = Interval.point(other, self.bits)
        self._check(other)
        return Interval(self.lo + other.lo, self.hi + other.hi, self.bits)

    __radd__ = __add__

    def __neg__(self) -> Interval:
        return Interval(-self.hi, -self.lo, self.bits)

    def __sub__(self, other: Interval | Rational) -> Interval:
        return self + (-other)

    def __rsub__(self, other: Rational) -> Interval:
        return -self + other

    def __mul__(self, other: Interval | Rational) -> Interval:
        if not isinstance(other, Interval):
            factor = _rational(other)
            a, b = self.lo * factor.numerator, self.hi * factor.numerator
            return Interval(min(a, b) // factor.denominator,
                            _ceil_div(max(a, b), factor.denominator), self.bits)
        self._check(other)
        products = (self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi)
        scale = 1 << self.bits
        return Interval(min(products) // scale,
                        _ceil_div(max(products), scale), self.bits)

    __rmul__ = __mul__

    def __truediv__(self, other: Rational) -> Interval:
        other = _rational(other)
        if not other:
            raise ZeroDivisionError("Division by zero.")
        return self * (1 / other)

    def reciprocal(self) -> Interval:
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("Reciprocal interval includes zero.")
        return Interval.bounds(1 / self.upper, 1 / self.lower, self.bits)

    def square(self) -> Interval:
        scale = 1 << self.bits
        low = 0 if self.lo <= 0 <= self.hi else min(self.lo**2, self.hi**2)
        high = max(self.lo**2, self.hi**2)
        return Interval(low // scale, _ceil_div(high, scale), self.bits)

    def sqrt(self) -> Interval:
        if self.lo < 0:
            raise ValueError("Square root requires a nonnegative interval.")
        lower_square = self.lo << self.bits
        upper_square = self.hi << self.bits
        low, high = isqrt(lower_square), isqrt(upper_square)
        if high * high < upper_square:
            high += 1
        return Interval(low, high, self.bits)


class UnverifiedStep(RuntimeError):
    """The requested enclosure could not be proved; no successful step is returned."""

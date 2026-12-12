"""Outward enclosures of pi and log with explicit elementary tails."""

from fractions import Fraction as F
from functools import lru_cache

from .validated_three_body import Interval as I


def _ln_unit(x):
    """Enclose ln(x) for dyadic x in [1,2]."""
    if not 1 <= x.lower <= x.upper <= 2:
        raise ValueError("Out of range for logarithm reduction")
    z = (x - 1) * (x + 1).reciprocal()
    square = z.square()
    s = I.point(0, x.bits)
    n = (x.bits + 11) // 3 + 1
    for j in reversed(range(n)):
        s = I.point(F(1, 2 * j + 1), x.bits) + s * square
    return 2 * z * s + I.bounds(0, F(3, 3 ** (2 * n + 1)), x.bits)


def log(x):
    if x.lo <= 0:
        raise ValueError("Log needs a positive argument")
    log2 = _ln_unit(I.point(2, x.bits))

    def bound(n):
        k = n.bit_length() - 1
        reduced = I.point(F(n, 1 << k), x.bits)
        return (k - x.bits) * log2 + _ln_unit(reduced)

    return I(bound(x.lo).lo, bound(x.hi).hi, x.bits)


@lru_cache(maxsize=32)
def pi(bits):
    def atan_inverse(k):
        n = bits // 4 + 4
        a = sum(F((-1) ** j, (2 * j + 1) * k ** (2 * j + 1)) for j in range(n))
        b = a + F((-1) ** n, (2 * n + 1) * k ** (2 * n + 1))
        return I.bounds(min(a, b), max(a, b), bits)

    return 16 * atan_inverse(5) - 4 * atan_inverse(239)

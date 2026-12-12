"""Coefficient convolution and magnitude for the first turning point."""
from fractions import Fraction as F

from .validated_three_body import Interval as I


def conv(a, b, j):
    return sum(
        (a[i] * b[j - i] for i in range(max(0, j - len(b) + 1), min(len(a), j + 1))),
        I.point(0, a[0].bits),
    )


def mag(x):
    return max(abs(x.upper), abs(x.lower))

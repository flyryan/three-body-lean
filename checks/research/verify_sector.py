"""Rational proof of the clearance and sector bounds for equal masses.

All inequalities use rational arithmetic with outward dyadic square roots.
No ODE propagation or table of solutions is used.
"""

import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.validated_three_body import Interval as I

BITS = 96
UNIT = 1 << BITS


def low(a):
    return F((a * UNIT).__floor__(), UNIT)


def root(a):
    a = F(a)
    return F(isqrt((a.numerator * UNIT**2) // a.denominator), UNIT)


def upper(a):
    return root(a) + F(1, UNIT)


def step(p, l, f):
    """Lower bound on y from y >= p + l*sqrt(max(0,f-y^2))."""
    f, l = low(f), low(l)
    if f <= p * p:
        return p
    x = max(p, low((p + l * root((1 + l * l) * f - p * p)) / (1 + l * l)))
    assert x >= p and (x - p) ** 2 <= l * l * (f - x * x)
    return x


def short_side(s):
    return 1 / s + 2 / upper((3 - s * s) / 2)


def side_lower(n=1000):
    p = root(3)
    records = {}
    for j in range(n, 30 * n // 100, -1):
        s, t = F(j, n), F(j - 1, n)
        p = step(p, (s - t) / (2 * upper(2 - t * t)), short_side(s))
        if t * 100 in (61, 55, 40, 35, 30):
            records[t * 100] = p * p
    return records


def height_lower(n=1000):
    p = root(3)
    for j in range(n):
        a, b = F(j, n), F(j + 1, n)
        x = 2 * a / (1 + a * a)
        floor = 1 / upper(1 + x) + 2 / upper(1 - x / 2)
        p = step(p, (b - a) / (2 * (1 + b * b)), floor)
    return p * p


def lateral_turn(a, b):
    # Worst possible normalized inner distance minimum, with the force
    # evaluated at the endpoint angle maximizing V and V_s.
    s = I.bounds(a, b, BITS)
    one = I.point(1, BITS)
    A = (3 - s.square()) / 2
    ratio = (3 * (2 - s.square())).sqrt() / 2
    B = s * ratio
    dB = 2 * ratio * (1 - s.square()) * (2 - s.square()).reciprocal()
    U = s.reciprocal()
    dU = -U.square()
    for sign in (-1, 1):
        x = (A + B * sign).sqrt().reciprocal()
        U += x
        dU += x * x * x * (s - sign * dB) / 2
    D = U + dU * s * (2 - s.square()) * (one - s.square()).reciprocal() / 4
    return D.upper


def audit():
    # The bounds in the proof are rounded away from the critical values.
    records = side_lower()
    first = height_lower()
    assert first > F("3.40")
    assert 1 / F(".61") + 2 / root((3 - F(".61") ** 2) / 2) < F("3.39")
    assert records[30] > F("3.45") and short_side(F(2, 5)) > F("4.17")
    top = F(442, 125)
    assert 5 / root(2) < top
    recovery = F(1, 20) * root((F("4.17") - top) / 2)
    assert root(F("3.45")) + recovery > upper(top)
    print("First syzygy d lower", float(first))
    print(
        "At s=.30, d lower",
        float(records[30]),
        "return sqrt(d) lower",
        float(root(F("3.45")) + recovery),
    )
    for a, b, threshold in [
        (30, 35, "3.37"),
        (35, 40, "3.20"),
        (40, 55, "3.10"),
        (55, 61, "3.10"),
    ]:
        limit = max(
            lateral_turn(F(j, 5000), F(j + 1, 5000)) for j in range(a * 50, b * 50)
        )
        print(
            "Band",
            a,
            b,
            "turn upper",
            float(limit),
            "d lower",
            float(records[b]),
            flush=True,
        )
        assert limit < F(threshold) < records[b]
    # The root update handles the inactive bound and the initial equality.
    assert step(F(2), F(1), F(3)) == 2
    assert step(F(3), F(5), F(9)) == 3
    print("All normalized gaps exceed .61 on the specified ejection prefixes.")
    print("The binary meridians are excluded after first syzygy on these arcs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled. Remove -O and -OO.")
    audit()

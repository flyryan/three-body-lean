"""Check the exact time screen independently on rational-distance starts."""

import argparse
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from random import Random

from equations import require

I = range(3)
LINE = ((-1, 0, 0), (0, 0, 0), (1, 0, 0))
TRIANGLE = ((0, 0, 0), (3, 0, 0), (0, 4, 0))


def collinear(speeds):
    return tuple((v, 0, 0) for v in speeds)


def jobs():
    delta = F(1, 10**40)
    # Negative energy. The minimum is the far endpoint.
    for t in (F(99, 100), 1 - delta, F(1), 1 + delta, F(2)):
        for sign in (-1, 1):
            yield (1, 1, 1), F(4, 5), LINE, collinear((0, 0, 0)), sign * t
    # Zero energy. A change in sign selects a different time direction.
    for t in (F(1, 2) - delta, F(1, 2), F(1, 2) + delta, F(-4), F(0)):
        yield (1, 1, 1), F(2, 5), LINE, collinear((1, 0, -1)), t
    # Positive energy. At g=6/5 the polynomial vanishes at the interior
    # minimum t=1/2 even though its value at the requested time 1 is 2.
    for g in (F(6, 5) - delta, F(6, 5), F(6, 5) + delta):
        yield (1, 1, 1), g, LINE, collinear((3, -2, -1)), F(1)
    rng = Random(319)
    for j in range(256):
        m = tuple(rng.randint(1, 11) for _ in I)
        g = F(rng.randint(1, 31), rng.randint(1, 11))
        x = LINE if j % 2 else TRIANGLE
        if j % 4 < 2:
            # Scaled initial positions plus a common drift give zero spin.
            k = F(rng.randint(-7, 7), rng.randint(1, 7))
            v = tuple(tuple(k * x[i][a] + a for a in I) for i in I)
        else:
            v = tuple(
                tuple(F(rng.randint(-5, 5), rng.randint(1, 7)) for _ in I) for _ in I
            )
        t = F(rng.randint(-20, 20), rng.randint(1, 31))
        yield m, g, x, v, t


def reference(m, g, x, v, t):
    # Use center-of-mass coordinates and direct minimization, including
    # the vertex if it is inside the time interval.
    def center(rows):
        return tuple(sum(m[i] * F(rows[i][a]) for i in I) / sum(m) for a in I)

    def product(left, right):
        return sum(
            m[i] * (left[i][a] - center(left)[a]) * (right[i][a] - center(right)[a])
            for i in I
            for a in I
        )

    cx, cv = center(x), center(v)
    spin = any(
        sum(
            m[i]
            * (
                (x[i][a] - cx[a]) * (v[i][b] - cv[b])
                - (x[i][b] - cx[b]) * (v[i][a] - cv[a])
            )
            for i in I
        )
        for a in I
        for b in I
        if a < b
    )
    potential = F(0)
    for i in I:
        for j in range(i):
            norm2 = sum((x[i][a] - x[j][a]) ** 2 for a in I)
            d = isqrt(norm2)
            require(d * d == norm2 and d > 0, "distance")
            potential += g * m[i] * m[j] / d
    energy = product(v, v) / 2 - potential
    scale = max(energy, 2 * energy)
    r = product(x, v)
    size = product(x, x)
    points = [F(0), t]
    if scale > 0 and min(0, t) < -r / scale < max(0, t):
        points.append(-r / scale)
    lo = min(size + 2 * r * u + scale * u * u for u in points)
    return spin, lo


def check(path):
    stats = Counter()
    rows = iter(path.read_text(encoding="ascii").splitlines())
    for i, job in enumerate(jobs(), 1):
        spin, lo = reference(*job)
        t = job[-1]
        a, b, c = (str(x).lower() for x in (spin, lo > 0, spin or lo > 0))
        require(
            next(rows) == f"query {i} time {t} spin {a} quadratic {b} guaranteed {c}",
            f"screen {i}",
        )
        stats["total"] += 1
        stats["exact ties"] += lo == 0
        stats["passed at zero spin"] += not spin and lo > 0
        stats["only spin"] += spin and lo <= 0
        stats["inconclusive"] += not spin and lo <= 0
    require(next(rows, None) is None, "extra output")
    require(min(stats.values()) > 0, "missing test class")
    print("PASS", dict(stats))


def inputs():
    for m, g, x, v, t in jobs():
        print(*m, g, *sum(x, ()), *sum(v, ()), t, F(1, 10**6))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("results", nargs="?", type=Path)
    args = parser.parse_args()
    if args.results:
        check(args.results)
    else:
        inputs()

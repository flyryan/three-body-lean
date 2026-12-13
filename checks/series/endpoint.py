"""Check the radial endpoint decision from differences of Cartesian forces.

Use rational multiples of square roots, grouping by rational-square
ratios. For the energy sign, use outward rational bounds until disjoint.
"""

import sys
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import isqrt
from pathlib import Path
from random import Random

from equations import require

I = range(3)
pairs = ((0, 1), (1, 2), (2, 0))
LINE = ((-1, 0, 0), (0, 0, 0), (1, 0, 0))
TRI = ((1, 1, 0), (1, 0, 1), (0, 1, 1))
SMALL = F(1, 10**40)
ZERO = ((0, 0, 0),) * 3


def difference(a, b):
    return tuple(a[j] - b[j] for j in I)


def sq(v):
    return sum(x * x for x in v)


def rational_root(u):
    a, b = isqrt(u.numerator), isqrt(u.denominator)
    if a * a == u.numerator and b * b == u.denominator:
        return F(a, b)
    return None


def classes(dist):
    reps = []
    result = []
    for u in dist:
        for i, r in enumerate(reps):
            f = rational_root(u / r)
            if f is not None:
                result.append((i, f))
                break
        else:
            result.append((len(reps), F(1)))
            reps.append(u)
    return result


def energy_sign(k, terms):
    # The potential is a sum of positive square roots. Endpoints
    # come from floor square roots of scaled integer ratios.
    for bits in [32, 128, 256, 512, 1024, 2048]:
        a = b = F(0)
        for u in terms:
            root = rational_root(u)
            if root is not None:
                a += root
                b += root
            else:
                j = isqrt((u.numerator << (2 * bits)) // u.denominator)
                a += F(j, 1 << bits)
                b += F(j + 1, 1 << bits)
        if k < a:
            return -1
        if k > b:
            return 1
        if k == a == b:
            return 0
    raise ArithmeticError("energy sign unresolved")


def reference(m, g, x, v):
    ds = tuple(sq(difference(x[i], x[j])) for i, j in pairs)
    require(min(ds) > 0 and min(*m, g) > 0, "invalid data")
    factors = classes(ds)
    # Write the acceleration as a sum over radical classes. Test
    # proportionality on differences, without choosing a center or
    # calculating the expected gravitational scale.
    acc = [[[F(0) for _ in I] for _ in I] for _ in I]
    for (i, j), d, (c, w) in zip(pairs, ds, factors, strict=True):
        for k in I:
            z = g * (x[j][k] - x[i][k]) / (d * w)
            acc[c][i][k] += m[j] * z
            acc[c][j][k] -= m[i] * z

    def parallel(u):
        dx = [x[j][k] - x[i][k] for i, j in pairs for k in I]
        du = [u[j][k] - u[i][k] for i, j in pairs for k in I]
        a = next(t for t, val in enumerate(dx) if val)
        return all(du[b] * dx[a] == dx[b] * du[a] for b in range(len(dx)))

    radial = parallel(v)
    central = all(parallel(z) for z in acc)
    drift = tuple(sum(m[j] * v[j][k] for j in I) / sum(m) for k in I)
    kinetic = sum(m[j] * sq(difference(v[j], drift)) for j in I) / 2
    terms = [(g * m[i] * m[j]) ** 2 / d for (i, j), d in zip(pairs, ds, strict=True)]
    sign = energy_sign(kinetic, terms)
    result = (
        "nonnegative"
        if sign >= 0
        else "collapse"
        if radial and central
        else "continues"
    )
    return radial, central, result, sign


def change_one(q, i, j, h):
    return tuple(tuple(q[r][s] + (h if (r, s) == (i, j) else 0) for s in I) for r in I)


def cases():
    unit = (1, 1, 1)
    yield unit, F(429, 311), LINE, ZERO
    yield (
        unit,
        F(429, 311),
        tuple((F(j, 7), 0, 0) for j in (3, -8, 5)),
        tuple((F(j, 7), 0, 0) for j in (-13, 2, 11)),
    )
    yield unit, F(4, 5), LINE, ZERO
    yield (2, 3, 5), 1, TRI, ((3, -4, 7),) * 3
    yield (2, 3, 5), 1, change_one(TRI, 0, 2, SMALL), ((3, -4, 7),) * 3
    for g in [F(2, 5) - SMALL, F(2, 5), F(2, 5) + SMALL]:
        yield unit, g, LINE, LINE
    # Symmetric and asymmetric collinear central configurations,
    # an equilateral triangle in space and two unbalanced shapes.
    rng = Random(310311)
    for m, q in [
        ((1, 8, 32), ((-1, 0, 0), (0, 0, 0), (2, 0, 0))),
        ((2, 9, 2), LINE),
        ((5, 7, 11), TRI),
        ((5, 7, 11), LINE),
        ((2, 3, 5), ((0, 2, 4), (3, 1, -2), (5, 2, 3))),
    ]:
        for order in permutations(I):
            labels = tuple(m[j] for j in order)
            delta = tuple(rng.randrange(-5, 6) for j in I)
            drift = tuple(rng.randrange(-6, 7) for j in I)

            # A rational orthogonal transformation and a translation.
            def move(a, delta=delta):
                x, y, z = a
                return (
                    F(3 * x + 4 * z, 5) + delta[0],
                    y + delta[1],
                    F(-4 * x + 3 * z, 5) + delta[2],
                )

            points = tuple(move(q[j]) for j in order)
            for speed in [F(0), F(-1, 5), F(1, 5), F(19)]:
                v = tuple(tuple(speed * r[j] + drift[j] for j in I) for r in points)
                yield labels, 1, points, v
                yield labels, 1, points, change_one(v, 2, 1, SMALL)
                new = change_one(points, 0, 2, -SMALL)
                yield (
                    labels,
                    1,
                    new,
                    tuple(tuple(speed * r[j] + drift[j] for j in I) for r in new),
                )
    for _ in range(120):

        def sample():
            return F(rng.randrange(-10, 11), rng.randrange(1, 10))

        m = tuple(rng.randrange(1, 9) for _ in I)
        g = F(rng.randrange(1, 8), rng.randrange(1, 5))
        x = tuple(tuple(sample() for _ in I) for _ in I)
        v = tuple(tuple(sample() for _ in I) for _ in I)
        yield m, g, x, v


def exact():
    for m, g, x, v in cases():

        def group(rows):
            return tuple(tuple(map(F, row)) for row in rows)

        yield tuple(map(F, m)), F(g), group(x), group(v)


def line(job):
    m, g, x, v = job
    return " ".join(map(str, (*m, g, *(u for q in (x, v) for row in q for u in row))))


def check(path):
    counts = Counter()
    for i, (job, output) in enumerate(
        zip(exact(), Path(path).read_text().splitlines(), strict=True), 1
    ):
        r, c, result, sign = reference(*job)
        expected = f"query {i} velocity {str(r).lower()} central {str(c).lower()} endpoint {result}"
        require(output == expected, f"{i} got {output}, expected {expected}")
        counts[result] += 1
        counts["zero energy"] += int(sign == 0)
        counts[(r, c)] += 1
    print("PASS", i, "records", dict(counts))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for row in exact():
            print(line(row))
    elif len(sys.argv) == 2:
        check(sys.argv[1])
    else:
        raise SystemExit("usage: endpoint.py [results]")

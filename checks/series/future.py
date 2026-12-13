"""Independent checks for inspect and future on rational physical inputs.

Use the samples in endpoint.py and extra cases near strict boundaries.
Signs of linear combinations of roots use rational-square classes and
explicit rational intervals. The energy grid is searched by bisection on
integer indices, independently of the recursion in the Lean program.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from endpoint import (
    LINE,
    I,
    change_one,
    difference,
    exact,
    line,
    pairs,
    rational_root,
    sq,
)
from equations import require


def sign(q, terms):
    """Sign of q + sum(c * sqrt(x)). Group exact cancellations first."""
    reps = {F(1): q}
    for c, x in terms:
        require(x > 0, "nonpositive radicand")
        for y in reps:
            t = rational_root(x / y)
            if t is not None:
                reps[y] += c * t
                break
        else:
            reps[x] = c
    q = reps.pop(F(1))
    terms = [(c, x) for x, c in reps.items() if c]
    if not terms:
        return int(q > 0) - int(q < 0)
    for bits in (64, 256, 1024, 2048):
        lo = hi = q
        for c, x in terms:
            k = isqrt((x.numerator << (2 * bits)) // x.denominator)
            a, b = c * F(k, 1 << bits), c * F(k + 1, 1 << bits)
            lo += min(a, b)
            hi += max(a, b)
        if lo > 0 or hi < 0:
            return 1 if lo > 0 else -1
    raise ArithmeticError("unresolved sign")


def physical(job):
    m, g, x, v = job

    def centered(y):
        center = tuple(sum(m[i] * y[i][j] for i in I) / sum(m) for j in I)
        return [difference(row, center) for row in y]

    def prod(a, b):
        return sum(m[k] * a[k][j] * b[k][j] for k in I for j in I)

    q, u = centered(x), centered(v)
    spin = any(
        sum(m[k] * (q[k][i] * u[k][j] - q[k][j] * u[k][i]) for k in I) for i, j in pairs
    )
    size, r, kin = prod(q, q), prod(q, u), prod(u, u) / 2
    k2 = g * g * sum(m[i] * m[j] for i, j in pairs) ** 3 / sum(m)
    neg = [(-g * m[i] * m[j], 1 / sq(difference(x[i], x[j]))) for i, j in pairs]
    return spin, size, r, kin, neg, k2


def grid(kin, neg, cap, n):
    lo, hi = 0, 1 << n
    while hi - lo > 1:
        j = (lo + hi) // 2
        if sign(kin - cap * F(j, 1 << n), neg) < 0:
            hi = j
        else:
            lo = j
    return cap * F(lo, 1 << n)


def ref(job, t, n, bits):
    spin, size, r, kin, neg, k2 = physical(job)
    e = sign(kin, neg)

    def deficit(z):
        return (
            e >= 0
            and sign(kin - min(0, z) ** 2 / (2 * size), neg + [(F(1), k2 / size)]) > 0
        )

    # Minimize the known quadratic over the full interval.
    def quadratic():
        a = r * t
        factor = (2 if e >= 0 else 1) * t * t

        def plus(q):
            return sign(kin * factor + q, [(factor * c, x) for c, x in neg])

        if a < 0 and plus(a) > 0:
            return plus(-a * a / size) > 0
        return plus(size + 2 * a) > 0

    z = r if t >= 0 else -r
    lower = floor = None
    if e >= 0 and z < 0:
        cap = r * r / (2 * size)
        b = grid(kin, neg, cap, n) / cap
        lower = (
            size
            / abs(r)
            * sum((b**j * (F(1, 2 * j + 1) - F(1, 2 * j + 3)) for j in range(n)), F(0))
        )
        if abs(t) < lower:
            floor = size * (1 - abs(t) / lower) ** 2
    old = quadratic()
    early = floor is not None
    ok = spin or old or deficit(z) or early
    horizon = None
    if e >= 0:
        y = 4 * size**3 / (81 * k2)
        # Bisect the fourth power directly.
        lo, hi = 0, 1
        while F(hi, 1 << bits) ** 4 <= y:
            hi *= 2
        while hi - lo > 1:
            j = (hi + lo) // 2
            if F(j, 1 << bits) ** 4 <= y:
                lo = j
            else:
                hi = j
        horizon = F(hi, 1 << bits)
    return (
        t,
        spin,
        old,
        deficit(z),
        lower,
        early,
        floor,
        "guaranteed" if ok else "undecided",
    ), (
        e >= 0,
        horizon,
        spin,
        deficit(r),
        "complete" if spin or deficit(r) else "undecided",
    )


def special():
    x = tuple(tuple(map(F, p)) for p in LINE)
    for g, s, d in [(1, 2, 0), (1, 2, F(1, 2)), (F(2, 5), 1, 0), (1, -2, 0)]:
        v = tuple((F(a), F(0), F(0)) for a in (s + d, -2 * d, d - s))
        yield ((F(1),) * 3, F(g), x, v)
    for delta in (F(0), F(1, 10**40), F(-1, 10**40)):
        points = ((F(0), F(0), F(0)), (F(1), F(1), F(0)), (F(1), F(0), F(1)))
        v = tuple(tuple(-5 * y for y in row) for row in points)
        yield (F(2), F(3), F(5)), F(1), change_one(points, 0, 0, delta), v


def jobs():
    times = (F(9, 25), F(100), F(2, 3), F(-9, 25), F(1, 7), F(-1, 7), F(0))
    yield from zip(special(), times, strict=True)
    for i, job in enumerate(exact()):
        yield job, (F(1, 100), F(-1, 100), F(1), F(-2), F(0))[i % 5]


def text(x):
    if x is None:
        return "n/a"
    return str(x).lower()


def expected(i, row, tags):
    return f"query {i}" + "".join(
        f" {k} {text(x)}" for k, x in zip(tags.split(), row, strict=True)
    )


def check(path, n, bits):
    count = Counter()

    def lines(suffix):
        return Path(f"{path}.{suffix}").read_text().splitlines()

    for i, ((job, t), a, b) in enumerate(
        zip(jobs(), lines("inspected"), lines("tested"), strict=True), 1
    ):
        r, s = ref(job, t, n, bits)
        for got, want in [
            (
                a,
                expected(
                    i, r, "time spin quadratic speedDeficit lower early floor verdict"
                ),
            ),
            (b, expected(i, s, "nonnegative horizon spin speedDeficit future")),
        ]:
            require(got == want, f"{i} got {got}, expected {want}")
        count[r[-1]] += 1
        if r[5]:
            count["strict clock"] += 1
        if r[-1] == "guaranteed" and not (r[1] or r[2]):
            count["added"] += 1
        if s[-1] == "complete":
            count["whole future"] += 1
        if s[3] and not s[2]:
            count["speed only"] += 1
    print(f"PASS {i} pairs of queries", dict(count))


def emit(path):
    with (
        Path(f"{path}.positions").open("w") as a,
        Path(f"{path}.states").open("w") as b,
    ):
        for job, t in jobs():
            print(line(job), t, "1/10", file=a)
            print(line(job), file=b)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("name")
    p.add_argument("--check", action="store_true")
    p.add_argument("--terms", type=int, default=3)
    p.add_argument("--bits", type=int, default=8)
    args = p.parse_args()
    if args.check:
        check(args.name, args.terms, args.bits)
    else:
        emit(args.name)

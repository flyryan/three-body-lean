"""Cross-check the three endpoint answers against exact physical calculations.

Generate positions and velocities once. The Lean programs read the original
fractions. Here the force test uses differences rather than the estimated
scalar of proportionality. The speed comparison cancels the contribution
of a common radial velocity by projecting it out first.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path

from endpoint import I, line, reference, sq
from equations import require
from future import expected, jobs, physical, ref, sign

POINTS = ((0, 0, 0), (3, 0, 0), (0, 4, 0))
MASSES = (F(1), F(2), F(7, 9))
CRITICAL = F(4725, 208)
FREE = F(28080, 3587)
TINY = F(1, 10**40)


def launch(g, a, b, order=(0, 1, 2), shift=False):
    v = ((2 * b, 0, 0), (-3 * a - b, 0, 0), (0, -4 * a, 0))

    def apply(rows, c):
        return tuple(
            tuple(F(rows[i][j]) + (F(c - 5 * j, 7 + j) if shift else 0) for j in I)
            for i in order
        )

    return tuple(MASSES[i] for i in order), g, apply(POINTS, 2), apply(v, -7)


def data():
    yield launch(CRITICAL, 2, 1), F(12)
    yield launch(FREE, 1, 0), F(2, 3)
    yield from jobs()
    for perm in permutations(I):
        for shifted in (False, True):
            for eps in (0, -TINY, TINY):
                for rate in (2, 13, 10**20, -3):
                    yield launch(CRITICAL + eps, rate, 1, perm, shifted), F(12)
                for delta in (-TINY, 0, TINY):
                    yield launch(FREE + eps, 1, 0, perm, shifted), F(2, 3) + delta
    for v in (F(1), -F(1)):
        for eps in (0, -TINY, TINY):
            for rate in (F(1), -F(1), F(2), -F(2)):
                yield launch(CRITICAL, rate, v + eps), F(2, 3)


def projected(job):
    m, _, x, v = job
    spin, size, r, kin, neg, k2 = physical(job)
    # Work in the moving center frame and remove a common dilation.
    w = [[v[i][j] - r * x[i][j] / size for j in I] for i in I]
    cm = [sum(m[i] * w[i][j] for i in I) / sum(m) for j in I]
    residual = sum(m[i] * sq(tuple(w[i][j] - cm[j] for j in I)) for i in I) / 2
    require(kin == residual + r * r / (2 * size), "orthogonal projection")
    speed_sign = sign(residual, neg + [(F(1), k2 / size)])
    order = 1 if r >= 0 else speed_sign
    return spin, size, r, order


def answer(job):
    radial, central, _, e = reference(*job)
    spin, size, r, order = projected(job)
    edge = "n/a" if e < 0 else ("above", "equal", "below")[1 + order]
    if spin or (e >= 0 and (order > 0 or (order == 0 and not (central and radial)))):
        result = "complete"
        date = "n/a"
    else:
        result = "impact" if radial and central else "beyond"
        date = 2 * size / (-3 * r) if e == 0 else "formula"
    return (
        ("negative", "zero", "positive")[1 + e],
        spin,
        edge,
        radial,
        central,
        date,
        result,
    )


def emit(base):
    with (
        base.with_suffix(".states").open("w") as s,
        base.with_suffix(".queries").open("w") as p,
    ):
        for job, t in data():
            print(line(job), file=s)
            print(line(job), t, "1/1000", file=p)


def check(base):
    def rows(ext):
        return base.with_suffix(ext).read_text().splitlines()

    counts = Counter()
    for i, ((job, t), out, row, extra) in enumerate(
        zip(data(), rows(".out"), rows(".screen"), rows(".zero"), strict=True), 1
    ):
        a = answer(job)
        want = expected(i, a, "energy spin inward radial central date result")
        require(out == want, f"state {i}: {out} vs {want}")
        require(extra == want, f"search depth zero {i}: {extra} vs {want}")
        s, _ = ref(job, t, 3, 8)
        *values, base_verdict = s
        date, status = a[-2:]
        if t >= 0 and (
            status == "complete"
            or (
                isinstance(date, F) and (t < date or (t == date and status == "beyond"))
            )
        ):
            verdict = "guaranteed"
        else:
            verdict = base_verdict
        want = expected(
            i,
            (*values, verdict),
            "time spin quadratic speedDeficit lower early floor verdict",
        )
        require(row == want, f"time {i}: {row} vs {want}")
        counts[status] += 1
        counts["speed equality"] += a[2] == "equal"
        counts["exact date"] += date == t
        counts["new guarantee"] += verdict != base_verdict
        if i <= 2:
            require(verdict == "guaranteed" and verdict != base_verdict, f"case {i}")
    print("PASS", i, "problems", dict(counts))
    require(
        all(
            counts[k]
            for k in (
                "complete",
                "impact",
                "beyond",
                "speed equality",
                "exact date",
                "new guarantee",
            )
        ),
        "coverage",
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("prefix", type=Path)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    (check if args.check else emit)(args.prefix)

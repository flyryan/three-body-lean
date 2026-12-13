"""Test the rational position program against a local Newtonian bound."""

import argparse
from pathlib import Path

from equations import require
from flint import arb as R
from flint import ctx
from flint import fmpq as Q

I = range(3)
DT = Q(1, 10**11)
TOL = Q(1, 10**26)


def cases():
    # All starting positions and velocities are in the original frame.
    yield (
        "seven",
        (3, 4, 5),
        1,
        ((1, 3, 0), (-2, -1, 0), (1, -1, 0)),
        (
            (Q(1, 10**6), 0, Q(1, 1000)),
            (Q(-3, 4 * 10**6), 0, Q(-2, 1000)),
            (0, 0, Q(1, 1000)),
        ),
        True,
    )
    yield (
        "moving",
        (1, 3, 5),
        Q(7, 8),
        ((1, 2, 3), (1, 2, -1), (3, 1, 2)),
        (
            (Q(1, 3), Q(1, 4), Q(-1, 5)),
            (Q(-1, 9), Q(2, 5), Q(1, 3)),
            (Q(2, 3), Q(-1, 2), Q(4, 7)),
        ),
        True,
    )
    x = ((0, 0, 0), (1, 1, 0), (1, 2, 3))
    u = (Q(2, 9), Q(1, 4), Q(5, 7))
    v = tuple(tuple(u[j] - Q(p[j], 12) for j in I) for p in x)
    yield "contracting", (2, 3, 7), 1, x, v, False
    yield (
        "line",
        (1, 2, 3),
        1,
        ((0, 0, 0), (0, 0, -1), (0, 0, 2)),
        ((0, 0, -1), (0, 0, 2), (0, 0, Q(1, 2))),
        False,
    )


def inputs():
    for label, m, g, x, v, _ in cases():
        print("#", label)
        for t in (-DT, Q(0), DT):
            print(*m, g, *sum(x, ()), *sum(v, ()), t, TOL)


def local_bound(m, g, x, v, t, tol=TOL):
    # Before any pair comes within d/2 the acceleration is bounded by A.
    # The displacement bound then prevents a first such crossing.
    d = min(max(abs(x[i][k] - x[j][k]) for k in I) for i in I for j in I if i < j)
    speed = max(sum(abs(q) for q in row) for row in v)
    mu = Q(g) * sum(m)
    A = 4 * mu / d**2
    require(2 * speed * abs(t) + A * t**2 < Q(d, 2), "protection")
    # Differentiate r/|r|^3. Bound its derivative by 4/|r|^3 times
    # relative speed, itself at most 2*(speed + A*|t|).
    jerk = 64 * mu * (speed + A * abs(t)) / d**3
    remainder = jerk * abs(t) ** 3 / 6
    require(remainder < tol / 1000, "third-order remainder")
    ans = []
    for i in I:
        acc = [R(0)] * 3
        for j in I:
            if i != j:
                diff = [x[j][k] - x[i][k] for k in I]
                r = R(sum(q * q for q in diff)).sqrt()
                acc = [acc[k] + g * m[j] * diff[k] / r**3 for k in I]
        ans.append([x[i][k] + t * v[i][k] + t**2 * acc[k] / 2 for k in I])
    return ans, R(remainder)


def parse(text):
    a, _, b = text.partition("/")
    return Q(int(a), int(b or 1))


def check(path):
    ctx.prec = 384
    lines = iter(path.read_text(encoding="ascii").splitlines())
    count = 0
    for label, m, g, x, v, spin in cases():
        for t in (-DT, Q(0), DT):
            count += 1
            header = next(lines).split()
            require(
                header[:8]
                == [
                    "query",
                    str(count),
                    "time",
                    str(t),
                    "tolerance",
                    str(TOL),
                    "spin",
                    str(spin).lower(),
                ],
                "query metadata",
            )
            require(header[8::2] == ["terms", "bits"], "order metadata")
            n, k = int(header[9]), int(header[11])
            require(n in (8, 16, 32, 64) and k == 8 * n + 32, "schedule")
            result = [tuple(map(parse, next(lines).split())) for _ in I]
            require(all(len(row) == 3 for row in result), "wrong component count")
            expected, tail = local_bound(m, g, x, v, t)
            for i in I:
                err = sum((result[i][j] - expected[i][j]) ** 2 for j in I)
                require(err.abs_upper().sqrt() + tail < R(TOL), f"position of body {i}")
            if t:
                require(
                    any(
                        abs(result[i][j] - x[i][j] - t * v[i][j]) > 10 * TOL
                        for i in I
                        for j in I
                    ),
                    "failed to resolve gravitational acceleration",
                )
            print(label, "time", t, "spin", spin, "terms", n, "bits", k, "PASS")
    require(next(lines, None) is None, "trailing data")
    print("PASS", count, "queries and", 3 * count, "absolute position vectors")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("results", nargs="?", type=Path)
    args = cli.parse_args()
    if args.results:
        check(args.results)
    else:
        inputs()

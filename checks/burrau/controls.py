"""Adverse cases and exact arithmetic checks for the integer calculation."""

import argparse
import contextlib
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path
from random import Random

import run as b


def insist(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


@contextlib.contextmanager
def switched(**kwargs):
    old = {k: getattr(b, k) for k in kwargs}
    try:
        for k, v in kwargs.items():
            setattr(b, k, v)
        yield
    finally:
        for k, v in old.items():
            setattr(b, k, v)


def deny(message, fn, *args):
    global failed_as_expected
    try:
        fn(*args)
    except ArithmeticError as e:
        if str(e) != message:
            raise
        failed_as_expected += 1
        return
    raise AssertionError("accepted bad example " + message)


def test():
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", default="fullportable.json")
    parser.add_argument("--log", default="portable2.out")
    args = parser.parse_args()
    print(hashlib.sha256(Path(b.__file__).read_bytes()).hexdigest(), "run.py")
    lines = Path(args.log).read_text().splitlines()
    claim_out = json.loads(lines[-1])
    insist(claim_out == {"interval": ["1", "1"]}, "JSON")
    print("directed-rounding / convolution tests")
    random = Random(610345)
    sizes = 0
    for n in range(3000):
        a = random.randrange(-(2**400), 2**400)
        d = random.randrange(1, 2**250)
        insist(b.up(a, d) - 1 < F(a, d) <= b.up(a, d), "ceil")
        x = [random.randrange(-(2**45), 2**45) for _ in range(random.randrange(41))]
        y = [random.randrange(-(2**45), 2**45) for _ in range(random.randrange(41))]
        k = random.randrange(81)
        insist(
            b.tail(x, y, k)
            == sum(
                abs(p * q)
                for i, p in enumerate(x)
                for j, q in enumerate(y)
                if i + j >= k
            ),
            "tail",
        )
        if x:
            j = n % len(x)
            insist(
                b.square(x, j) == sum(x[m] * x[j - m] for m in range(j + 1)), "square"
            )
        if x and y:
            j = n % min(len(x), len(y))
            insist(
                b.conv(x, y, j) == sum(x[m] * y[j - m] for m in range(j + 1)), "conv"
            )
        sizes += 1
    print("exact trials", sizes)
    S = b.S
    q = [-3 * S, -4 * S, 0, -4 * S]
    v = [0] * 4
    Q = [[S if i == j else 0 for i in range(8)] for j in range(8)]
    H = b.choose(q)
    start = q, v, Q, [0] * 8, 8 * H, H
    b.step(*start)
    # Force reserve, bootstrap and orthogonal frame.
    deny("force derivative", b.step, *start[:-1], 4 * H)
    deny("position tube", b.step, q, v, Q, [S] * 8, 8 * H, H)
    deny("singular proposed frame", b.rebox, [[0] * 8] * 8, [0] * 8, 1, 1)
    with switched(basis=lambda a, c: [[S] * 8] * 8):
        deny("ill-conditioned frame", b.step, *start)
    deny(
        "polynomial distance",
        b.edge_bounds,
        [S, 2 * S],
        [0, 0],
        [S * S, 4 * S * S],
        [S],
        H,
    )
    with switched(choose=lambda q: 0):
        deny("step size", b.check)
    # Fixed exit boxes in eight distinct directions. Probe each side.
    d = json.loads(Path(args.data).read_text())
    insist(
        d["S"] == S and d["t"] == 72 * S and d["checked"] == d["n"], "panel coverage"
    )
    summary = dict(
        zip(lines[0].split()[::2], map(int, lines[0].split()[1::2]), strict=True)
    )
    for a, s in [
        ("S", "denominator"),
        ("n", "panels"),
        ("floor", "distance_floor"),
        ("eq", "position_error"),
        ("ev", "velocity_error"),
    ]:
        insist(d[a] == summary[s], a)
    eps = [d["eq"]] * 4 + [d["ev"]] * 4
    b.endpoint(d["q"], d["v"], Q, [0] * 8, S)
    for var in ("q", "v"):
        for j in range(2):
            for sign in (-1, 1):
                for x, y in [(-5, 4), (-1, -1)]:
                    p = {a: d[a].copy() for a in ("q", "v")}
                    p[var][j] += x * sign * S
                    p[var][j + 2] += y * sign * S
                    deny("exit", b.endpoint, p["q"], p["v"], Q, [0] * 8, S)
    deny("exit", b.endpoint, d["q"], d["v"], Q, [S] * 8, S)
    # Check the true geometry of the interval corners with independent fractions.
    from itertools import product

    leave = 0
    for signs in product((-1, 1), repeat=8):
        x, y, u, v = [[], [], [], []]
        for p, X, Y in [(0, x, y), (4, u, v)]:
            a = [
                F(t + signs[p + i] * eps[p + i], S)
                for i, t in enumerate(d["q" if p == 0 else "v"])
            ]
            X.extend([a[i + 2] - a[i] for i in range(2)])
            Y.extend([-(4 * a[i] + 5 * a[i + 2]) / 9 for i in range(2)])
        r2 = sum(m * m for m in x)
        R2 = sum(m * m for m in y)
        D = sum(y[i] * v[i] for i in range(2))
        J = x[0] * u[1] - x[1] * u[0]
        insist(
            0 < r2 < 4 and R2 > 32**2 and D > 0 and D * D >= 4 * R2 and 4 * abs(J) > 1,
            "corner",
        )
        leave += 1
    print(
        "PASS",
        failed_as_expected,
        "adverse trials rejected,",
        leave,
        "diagnostic corners verified",
    )


failed_as_expected = 0
if __name__ == "__main__":
    test()

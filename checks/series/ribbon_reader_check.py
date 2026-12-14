"""Check the small forward and inverse commands against independent rational arithmetic.

Use the table exported by RunRibbon.lean and the 144-bit uncertainty
example from the signed-response checks. See checks/README.md.
"""

import subprocess
import sys
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from pathlib import Path

S = 1 << 96


def check(test, msg):
    if not test:
        raise ArithmeticError(msg)


def rows(path):
    inp = iter(path.read_text().splitlines())
    for j in range(7):
        p, e, d = map(int, next(inp).split())
        check(p == (23, 13)[j % 2], "pair order")
        for r in [e, d]:
            a = list(map(int, next(inp).split()))
            check(len(a) == 13 and r > 0, "row size")
            yield a, r
    check(not list(inp), "excess targets")


def evalpoly(p, x):
    return sum(a * x**i for i, a in enumerate(p))


def cap(p):
    return sum(i * abs(a) for i, a in enumerate(p))


def root(p, q, u, v):
    a, b = p[2], q[2]
    w = [b * c - a * d for c, d in zip(p, q)]
    check(w[2] == 0, "not cancelled")
    z = (b * u - a * v) * S
    l, r = Q(-1), Q(1)
    for _ in range(72):
        m = (l + r) / 2
        if (z - evalpoly(w, m)) * w[1] >= 0:
            l = m
        else:
            r = m
    return l + r  # twice the midpoint


def inverse(rr, f):
    estimates = {}
    for i, j in combinations(range(14), 2):
        estimates[i, j] = estimates[j, i] = root(rr[i][0], rr[j][0], f[i], f[j])
    # The seventh smallest of the 13 off-diagonal estimates in each row.
    row = [sorted(estimates[i, j] for j in range(14) if j != i)[6] for i in range(14)]
    return estimates, sorted(row)[6]


def targets_test(rr):
    check(len(rr) == 14, "target count")
    loss = []
    for i, j in combinations(range(14), 2):
        p, e = rr[i]
        q, d = rr[j]
        a, b = p[2], q[2]
        w = [b * c - a * v for c, v in zip(p, q)]
        m = 2 * abs(w[1]) - cap(w)
        check(m > 0 and w[2] == 0, "nonpositive inverse slope")
        err = Q(2 * (abs(b) * e + abs(a) * d), m)
        factor = Q(2 * (abs(b) + abs(a)) * S, m)
        check(err + Q(2, 2**72) < Q(7, 10**19) and factor <= 75012000, "inverse budget")
        loss.append((err, factor, i, j))
    for p, e in rr:
        check((1 << 80) * e + (1 << 12) * cap(p) <= S, "forward budget")
        w = p[0] + Q(p[2], 4)
        for x in [-1, 1]:
            check((evalpoly(p, Q(x)) - w) * p[2] > abs(p[2]) * e, "outer turn")
            check((w - evalpoly(p, Q(x, 4))) * p[2] > abs(p[2]) * e, "inner turn")
    e = max(loss)
    f = max(loss, key=lambda z: z[1])
    print(
        "91 pair inverses, 14 turns, 14 forward budgets. Worst error",
        float(e[0]),
        e[2:],
        "worst sensitivity",
        float(f[1]),
        f[2:],
        flush=True,
    )


def main():
    table, visits = map(Path, sys.argv[1:3])
    cmd = sys.argv[3:]
    if not cmd:
        raise ValueError("also supply the reader command")
    rr = list(rows(table))
    targets_test(rr)
    print("targets SHA256", sha256(table.read_bytes()).hexdigest())
    print("visit SHA256", sha256(visits.read_bytes()).hexdigest(), flush=True)

    def run(*args, ok=True):
        p = subprocess.run(
            cmd + list(map(str, args)),
            check=False,
            capture_output=True,
            text=True,
            timeout=240,
        )
        if not ok:
            check(p.returncode != 0, "bad request accepted")
            return
        if p.returncode:
            raise ValueError((p.stderr + p.stdout)[:1500])
        return p.stdout.splitlines()

    for m, δ in [
        ("-2", Q(0)),
        ("-1.2", Q(1, 2**27)),
        ("0", Q(1, 2**67)),
        ("1", Q(0)),
        ("3/2", Q(1, 2**40)),
        ("2", Q(1, 2**27)),
    ]:
        a = run("forward", m, δ)
        check(len(a) == 14, "reader output count")
        for j, ((p, e), line) in enumerate(zip(rr, a)):
            i, visit, pair, kind, c, r, l, u = line.split()
            check(
                [int(i), int(visit), int(pair), kind]
                == [j, j // 2 + 1, (23, 13)[(j // 2) % 2], ("time", "distance")[j % 2]],
                "label",
            )
            v = evalpoly(p, Q(m) / 2) / S
            rad = (e + δ * cap(p) / 2) / S
            check([Q(c), Q(r), Q(l), Q(u)] == [v, rad, v - rad, v + rad], "forecast")
        print("forward", m, "input error", δ, "all 14 exact", flush=True)
    src = visits.read_text().splitlines()
    check([int(a) for a in src[0].split()] == [7, 12] and len(src) == 9, "visit header")
    values = []
    eps = Q()
    for i, l in enumerate(src[2:]):
        p, a, b, c, d = map(Q, l.split())
        check(p == (23, 13)[i % 2] and a < b and c < d, "visit order")
        values.extend([(a + b) / 2, (c + d) / 2])
        eps = max(eps, (b - a) / 2, (d - c) / 2)
        for j, (lo, hi) in enumerate([(a, b), (c, d)]):
            q, r = rr[2 * i + j]
            v = evalpoly(q, Q(1, 2)) / S
            check(v - Q(r, S) < lo < hi < v + Q(r, S), "physical control")

    def probe(label, expected, *args):
        (line,) = run(*args)
        _, c, r, a, b = line.split()
        rad = Q(7, 10**19) + 75012000 * eps
        check(
            Q(c) == expected
            and Q(r) == rad
            and Q(a) == expected - rad
            and Q(b) == expected + rad,
            "estimate",
        )
        check(Q(a) <= 1 <= Q(b), "did not recover lambda=1")
        print(
            label,
            "estimate",
            expected,
            "absolute error",
            float(abs(expected - 1)),
            "radius",
            float(rad),
            flush=True,
        )

    pairs, clean = inverse(rr, values)
    probe("two times", pairs[6, 10], "two", eps, 6, values[6], 10, values[10])
    probe("clean", clean, "robust", eps, *values)
    for offset in [1, 3]:
        v = list(values)
        for k in range(6):
            v[(k * 5 + offset) % 14] = Q(-9999) if k % 2 else Q(9999)
        probe("six false", inverse(rr, v)[1], "robust", eps, *v)
    v = list(values)
    for i in [0, 2, 4, 5, 9, 13]:
        v[i] = None
    probe(
        "six erased",
        inverse(rr, [x or Q() for x in v])[1],
        "robust",
        eps,
        *[x or "?" for x in v],
    )
    for n in range(2, 15):
        kept = [(5 * i + n) % 14 for i in range(n)]
        bad = (n - 2) // 2
        v = ["?"] * 14
        for i, j in enumerate(kept):
            v[j] = values[j] if i >= bad else Q(10**24 if i % 2 else -(10**24))
        est = {}
        for i, j in combinations(kept, 2):
            est[i, j] = est[j, i] = root(rr[i][0], rr[j][0], v[i], v[j])
        rank = n // 2 - 1
        items = [sorted(est[i, j] for j in kept if i != j)[rank] for i in kept]
        expected = sorted(items)[rank]
        probe(f"{n} kept {bad} false", expected, "mixed", eps, *v)
    run("mixed", 0, *(["?"] * 13 + [1]), ok=False)
    run("mixed", 0, *(["?"] * 14), ok=False)
    print("13 partial lists and two insufficient reports checked")
    for bad in [
        ("forward", 3, 0),
        ("two", 0, 2, 1, 2, 1),
        ("robust", 0, *(["?"] * 7 + [0] * 7)),
        ("robust", 0, *([1] * 13)),
        ("forward", "1/0", 0),
        ("forward", 1, -1),
    ]:
        run(*bad, ok=False)
    print("six malformed or out-of-domain requests rejected")


if __name__ == "__main__":
    main()

"""Propose open brackets for entry and exit through the 3/5 distance surface.

Check the intervals in Lean on the same steps as the trajectory.
The proposal stops if it cannot resolve a sign or an endpoint.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

import newton_propose as np


def classify(panel, pair, digits):
    _idx, t, h, S, d, q, v, p = panel
    lbl, a, b = pair
    if 5 * d > 3 * S:
        return "high"
    gap = [p[3 * b + j] - p[3 * a + j] for j in range(3)]
    qq = np.dot(gap, gap)
    up, lo = 3 * S + 10 * q, 3 * S - 10 * q
    if 25 * np.low(qq) > up**2:
        return "high"
    if lo > 0 and 25 * np.cost(qq) < lo**2:
        return "low"
    w = [z.derivative() for z in gap]
    g = np.dot(gap, w)
    eg = 2 * q * np.cap(w) + 2 * h * v * (np.cap(gap) + 2 * q)
    d1 = np.low(g) > eg
    d2 = np.low(-g) > eg
    if not d1 and not d2:
        return "unsure"

    def sign(u):
        a, b = np.bound(qq, u)
        return 1 if 25 * a > up**2 else -1 if lo > 0 and 25 * b < lo**2 else 0

    e0, e1 = sign(F(0)), sign(F(1))
    if not (e0 and e1):
        return "ambiguous"
    if e0 == e1:
        return "same"
    z = qq * 25 - 9 * S * S
    tc = np.propose(z if d1 else -z, t, h, S, digits)
    left, right = F(tc - 1, 10**digits), F(tc + 1, 10**digits)
    if sign((left - t) / h) != e0 or sign((right - t) / h) != e1:
        return "precision"
    return ("out" if d1 else "in", lbl, left, right)


def generate(file, visits, digits):
    results = Counter()
    edges = []
    for row in np.panels(file):
        for pair in np.PAIRS:
            how = classify(row, pair, digits)
            if isinstance(how, tuple):
                edges.append(how)
                how = how[0]
            if how in ("unsure", "ambiguous", "precision"):
                raise ValueError(f"panel {row[0]}, pair {pair[0]}: {how}")
            results[how] += 1
    header, sep, *lines = Path(visits).read_text().splitlines()
    n, T = header.split()
    cuts = list(map(F, sep.split()))
    if (
        len(lines) != int(n)
        or len(cuts) != int(n) + 1
        or cuts[0] != 0
        or cuts[-1] != F(T)
        or len(edges) != 2 * int(n)
    ):
        raise ValueError("different number of events or wrong endpoints")
    edges.sort(key=lambda e: e[2])
    ports = []
    for j, line in enumerate(lines):
        m, lo, h, _, _ = line.split()
        sign0, p, a, b = edges[2 * j]
        sign1, q, c, d = edges[2 * j + 1]
        if (
            p != m
            or q != m
            or sign0 != "in"
            or sign1 != "out"
            or not (cuts[j] <= a < b <= F(lo) < F(h) <= c < d <= cuts[j + 1])
        ):
            raise ValueError(f"event {j + 1}: inconsistent times or labels")
        ports.append((a, b, c, d))
    return ports, results


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("file")
    ap.add_argument("visits")
    ap.add_argument("--out", required=True)
    ap.add_argument("--digits", type=int, default=34)
    args = ap.parse_args()
    if args.digits < 1:
        ap.error("digits must be positive")
    if Path(args.out).resolve() in {
        Path(args.file).resolve(),
        Path(args.visits).resolve(),
    }:
        ap.error("choose a distinct output")
    ports, results = generate(args.file, args.visits, args.digits)
    with Path(args.out).open("w") as f:
        for row in ports:
            print(*row, file=f)
    print(dict(results), len(ports), "pairs, each bracket width", F(2, 10**args.digits))

"""Propose steps for the family of launch speeds using the exported Lean table.

The input is the integer response *prediction* already under test. A coarse
planar Taylor scout chooses panel sizes. For each expected visit, define one
panel whose midpoint equals its predicted time as a polynomial. The verifier
must still prove existence, location, uniqueness and exclusion everywhere else.
"""

import argparse
from fractions import Fraction as F
from itertools import pairwise
from math import sqrt
from pathlib import Path

from newton_witness import distances, jets, seven


def rows(path):
    lines = Path(path).read_text().splitlines()
    if len(lines) != 21:
        raise ValueError("expected 7 event rows, three lines per event")
    for j in range(7):
        label, et, ed = map(int, lines[3 * j].split())
        t = list(map(int, lines[3 * j + 1].split()))
        d = list(map(int, lines[3 * j + 2].split()))
        if not (
            label == (23 if j % 2 == 0 else 13)
            and et > 0
            and ed > 0
            and len(t) == len(d) == 13
        ):
            raise ValueError(f"invalid event row {j + 1}")
        yield label, et, ed, t, d


def grid(table, safety, k, order=30, clock=32):
    if not 0.04 <= safety <= 0.36 or not 96 <= k <= 2048:
        raise ValueError("settings")
    A = 1 << 96
    events = list(rows(table))
    time = [F(t[0], A) for _, _, _, t, _ in events]
    shift = [[0] + t[1:] for _, _, _, t, _ in events]
    gap = [float(F(d[0], A)) for _, _, _, _, d in events]
    m, G, q, _ = seven()
    D = 1 << 160
    tick = 1 << clock

    def d0(a):
        return F(max(1, int(tick * safety * sqrt(a**3 / 12))), tick)

    width = [d0(a) for a in gap]
    left = [x - h / 2 for x, h in zip(time, width)]
    centers = [F()] + time + [F(12)]
    midpoint = [(a + b) / 2 for a, b in pairwise(centers)]
    shift.append([0] * 13)
    j = 0
    q = [x * D for x in q]
    v = [0] * 9
    value = [0] * 13
    t = F()
    while t < 12:
        a = min(distances(q, D))
        mark = 0
        if j < len(events) and t == left[j]:
            h = width[j]
            mark = j + 1
        else:
            end = left[j] if j < len(events) else F(12)
            h = d0(a)
            if end - t < h * F(5, 4):
                h = end - t
            if not h > 0:
                raise ArithmeticError("lost step")
        after = shift[j] if t >= midpoint[j] else value
        step = [F(y - x, A) for x, y in zip(value, after)]
        step[0] = h
        if not (sum(map(abs, step[1:])) < h / 8 and (h * 2**k).denominator == 1):
            raise ArithmeticError("invalid time change")
        if mark:
            if not value == after == shift[j]:
                raise ArithmeticError("off-center event")
            j += 1
        yield mark, [int(x * (1 << k)) for x in step]
        value = after
        p, _ = jets(m, G, q, v, h, order, D)
        q = [int(z(1)) for z in p]
        v = [round(F(int(z.derivative()(1)), 1) / h) for z in p]
        t += h
    if j != 7 or any(value):
        raise ArithmeticError("bad final time")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("table")
    ap.add_argument("output")
    ap.add_argument("--safety", type=float, default=0.125)
    ap.add_argument("--bits", type=int, default=352)
    ap.add_argument("--nodes", type=int, default=128)
    ap.add_argument("--max-order", type=int, default=280)
    ap.add_argument("--guard", type=int, default=176)
    ap.add_argument("--pieces", type=int, default=0)
    ap.add_argument("--order", type=int, default=30)
    a = ap.parse_args()
    seq = list(grid(a.table, a.safety, a.bits, a.order))
    if a.pieces:
        seq = seq[: a.pieces]
    with Path(a.output).open("w") as f:
        print(a.bits, a.nodes, a.max_order, a.guard, len(seq), file=f)
        for mark, h in seq:
            print(mark, *h, file=f)
    print(
        "panels",
        len(seq),
        "targets",
        [idx for idx, (mark, h) in enumerate(seq) if mark],
        "changes",
        sum(bool(any(h[1:])) for _, h in seq),
    )


if __name__ == "__main__":
    main()

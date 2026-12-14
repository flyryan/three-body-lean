"""Prepare scalar witness files for one adaptive inverse experiment.

Only the integer proposal is generated here. Use RunRefine.lean reference for
the physical checks before treating the readings as certified.
"""

import argparse
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

import newton_fast
import newton_propose
import newton_reprice
import newton_witness


def swift_bound(m, G, p, w, h, S):
    if m != (3, 4, 5) or G != 1:
        raise ValueError("unexpected model")
    gap = min(
        newton_propose.low(newton_propose.dot(g, g))
        for _, i, j in newton_propose.PAIRS
        for g in [[p[3 * j + k] - p[3 * i + k] for k in range(3)]]
    )
    if gap <= 0 or min(map(newton_propose.low, w)) <= 0:
        return None
    d = (isqrt(gap) * 1023) // 1024
    if d == 0:
        return None
    error, lip, _ = newton_reprice.charge(S, h, p, w, d)
    return d, error, lip


def reference(base, multiplier, bits=160, extra=0):
    if not (-2 <= multiplier <= 2 and 90 <= bits <= 512 and 0 <= extra <= 512):
        raise ValueError("parameter or precision outside test range")
    wtn = base.with_suffix(".wtn")
    visits = base.with_suffix(".visits")
    key = base.with_suffix(".key")
    if any(p.exists() for p in (wtn, visits, key)):
        raise FileExistsError(base)
    factory = newton_witness.seven
    old = newton_witness.bound
    newton_witness.bound = swift_bound
    masses, G, q, rates = factory()
    newton_witness.seven = lambda: (masses, G, q, [multiplier * v for v in rates])
    try:
        newton_fast.generate(Q(12), bits + 354 + extra, 0.125, 22, 80, 192, wtn)
    finally:
        newton_witness.seven = factory
        newton_witness.bound = old
    digits = len(str(2**bits))
    marks, cuts = newton_propose.scan(wtn, digits + 4, digits + 3, 500)
    if len(marks) != 7 or [a[0] for a in marks] != ["23", "13"] * 3 + ["23"]:
        raise ArithmeticError("unexpected event order")
    newton_propose.write(visits, marks, cuts)
    key.write_text(f"{multiplier} {bits}\n")
    print("proposed", base, multiplier, bits, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("base", type=Path)
    p.add_argument("multiplier", type=Q)
    p.add_argument("bits", type=int)
    p.add_argument("--extra", type=int, default=0)
    a = p.parse_args()
    reference(a.base, a.multiplier, a.bits, a.extra)

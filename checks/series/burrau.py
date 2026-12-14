"""Propose an integer Newtonian enclosure for the exact Pythagorean release.

This is a generator. The sample estimates are not interval evidence unless
the unchanged panel list is accepted by the independent Lean verifier.
"""

import argparse
from fractions import Fraction as F
from pathlib import Path

import newton_sizing


def rest():
    return (3, 4, 5), 1, [1, 3, 0, -2, -1, 0, 1, -1, 0], [0] * 9


def generate(
    out,
    stop=F(72),
    bits=1376,
    cube=1300,
    safety=0.125,
    guard=80,
    quiet=15,
    clockbits=28,
):
    if Path(out).exists():
        raise FileExistsError(out)
    old = newton_sizing.seven
    newton_sizing.seven = rest
    try:
        newton_sizing.generate(stop, bits, cube, safety, guard, out, quiet, clockbits)
    finally:
        newton_sizing.seven = old


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("out", type=Path)
    a.add_argument("--stop", type=F, default=F(72))
    a.add_argument("--bits", type=int, default=1376)
    a.add_argument("--cube", type=int, default=1300)
    a.add_argument("--safety", type=float, default=0.125)
    a.add_argument("--guard", type=int, default=80)
    a.add_argument("--quiet", type=int, default=15)
    a.add_argument("--clockbits", type=int, default=28)
    generate(**vars(a.parse_args()))

"""Recheck velocity bands with exact integers and fractions.

Read the WaveRun transcript and an independent WaveBand invocation at one
precision. Neither input is trusted to be consistent with the other. The
dynamical implications use the Lean theorems and require the source interval
to enclose the true limiting zero.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import isqrt
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def check(interval, band, b):
    mode, x, work, order, rounds, lhs, rhs = interval.split()
    kind, y, bits, prec, level, count, center, den, start = band.split()
    require((mode, x, work, order, rounds) == (kind, y, prec, level, count),
            "settings or label changed")
    require(b == int(bits) and b >= 10, "expected B >= 10")
    require((mode == "p" and F(x) >= 1) or (mode == "e" and F(x) >= F(-2, 3)),
            "invalid input")
    lo, hi = F(lhs), F(rhs)
    require(-F(1, 200000) <= lo <= hi <= 0, "invalid launch bracket")
    m, d, n = map(int, (center, den, start))
    require(d == 2**(b + 8), "denominator")
    require(n == isqrt(30720 * 2**b), "pass index")
    require((hi - lo)*d <= 2, "insufficient precision")
    require(m == ((hi + lo)*d // 2) - 512, "wrong center")
    unit = F(1, 2**b)
    require(120 * 256 < unit*(n + 1)**2, "tail cutoff")
    # The endpoints below maximize and minimize the velocity mismatch over
    # the entire product of the two intervals.
    low = lo - F(m + 2, d)
    high = hi - F(m - 2, d)
    require(F(127, 64)*unit <= low <= high <= F(129, 64)*unit, "missed window")
    require(F(246, 1000)*low**2 > F(24, 25)*unit**2, "all-time floor")
    require(F(254, 1000)*(high + F(120, (n+1)**2))**2 < F(26, 25)*unit**2,
            "late ceiling")
    return mode, x


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("intervals", type=Path)
    ap.add_argument("bands", type=Path)
    ap.add_argument("b", type=int)
    args = ap.parse_args()
    originals = args.intervals.read_text().splitlines()
    outputs = args.bands.read_text().splitlines()
    require(originals and len(originals) == len(outputs), "missing rows")
    keys = [check(r, s, args.b) for r, s in zip(originals, outputs)]
    require(len(set(keys)) == len(keys), "duplicate cases")
    changes = 0
    for position in [2, 3, 4, 5, 6, 7, 8]:
        fields = outputs[0].split()
        fields[position] = str(int(fields[position]) + 1)
        try:
            check(originals[0], " ".join(fields), args.b)
        except ValueError:
            changes += 1
    require(changes == 7, "changed output was not rejected")
    print("B", args.b, "bands", len(keys), "index", isqrt(30720*2**args.b),
          "rejected", changes, "changes")


if __name__ == "__main__":
    main()

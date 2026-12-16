"""Check binary rounding and relative tolerances for the 41, 59 family.

Run python3 -B checks/research/impact_rounding.py from the project root.
Requires Python 3.10 or later and the standard library. Add --run to compare
with the built Lean implementation. The polynomial is shared with Lean.
"""

import argparse
from fractions import Fraction as F
from pathlib import Path
import subprocess
import tempfile

from impact_farey import load, neighbors, order, require


def code(q, n):
    # Floor after adding exactly one half. No floating-point rounding.
    return ((q.numerator << (n+1)) + q.denominator) // (2*q.denominator)


def direct(coeff, cap, bits):
    """Try all fractions between 56 and 57, including both endpoints."""
    sides = {16: [], 18: []}
    for d in range(1, cap+1):
        for i in range(d+1):
            q = F(56*d+i, d)
            sides[order(coeff, q)].append(q)
    for n, good in enumerate(bits):
        low, high = ({code(q, n) for q in sides[k]} for k in (16, 18))
        require(low.isdisjoint(high) == good, ("all fractions", cap, n))


def test(coeff, cap):
    left, right = neighbors(coeff, cap)
    h = (left + right) / (right - left)
    require(h.denominator == 1 and h.numerator % 2 == 1, ("integer", cap))
    factor = int(h)
    lim = factor.bit_length()
    half = 2*left*right/(left + right)
    require(half == left*(1 + 1/h) == right*(1 - 1/h), ("overlap", cap))
    require(112*cap < h < 114*cap**2, ("size", cap))
    bits = [code(left, n) != code(right, n) for n in range(lim+3)]
    a, b = [n for n, good in enumerate(bits) if good][:2]
    require(all(v == (i == a or b <= i) for i, v in enumerate(bits)), ("shape", cap))
    absolute = (2*left.denominator*right.denominator).bit_length()
    require(absolute in (b+1, b+2), ("absolute", cap))
    if cap <= 48:
        direct(coeff, cap, bits)
    for shift in (0, 1, 5):
        unit = (left+right)*2**shift
        x, y = left/unit, right/unit
        for i in range(lim+shift+3):
            require((code(x, i) != code(y, i)) == (i == shift or i >= shift+lim),
                    ("center", cap, i, shift))
    return cap, a, b, absolute, factor


def compare(rows, lean):
    caps = [r[0] for r in rows]
    src = """import ThreeBody.SpatialRoundingHistory
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
open Cut.Farey Reading.Grid
#eval do
  for d in (CAPS : List ℕ) do
    let t := (solve d).1
    let (i,j) := profile t
    IO.println s!"{d} {i} {j} {t.bits} {factor t}"
""".replace("CAPS", str(caps))
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"Check.lean"
        path.write_text(src)
        cmd = ([lean] if lean else ["lake", "env", "lean"])+[str(path)]
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode:
            raise RuntimeError(proc.stdout[:400]+proc.stderr[:400])
    got = [tuple(map(int, s.split())) for s in proc.stdout.splitlines() if s.strip()]
    require(got == rows, "Lean output")
    print("All", len(rows), "rows agree with Lean")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--lean", help="lean executable with LEAN_PATH already set")
    args = parser.parse_args()
    coeff = load()
    caps = [*range(1, 49), 100, 1000, 10**6, 1297222, 1297223, 2*10**6,
            3690844, 3690845, 10**9, 10**12, 2**53, 2**64, 2**128, 2**256]
    rows = [test(coeff, d) for d in caps]
    print("D, first rounding, second rounding, absolute places, relative divisor")
    for row in rows:
        print(*row)
    print("48 direct scans and", 3*len(rows), "changes of unit checked")
    if args.run:
        compare(rows, args.lean)


if __name__ == "__main__":
    main()

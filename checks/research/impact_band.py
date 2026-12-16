"""Locate the first and last order-18 integer split for three nearby heavy masses.

Run python3 -B checks/research/impact_band.py. Add --run to compare the four
boundary cases for each total with the Lean mass calculator. The theorem
MassBand.Window.physical justifies using interval searches on these inputs.
The script checks the arithmetic at the boundaries and does not prove that
the interval is connected.
"""

import argparse
from fractions import Fraction as F
import subprocess

from impact_order import verify
from impact_twenty import check


TOTAL = 10**6
EXAMPLES = {
    11701288: (486176, 486181),
    11701300: (486140, 486217),
    11701380: (486072, 486285),
}


def endpoints(a):
    cache = {}

    def order(j):
        if j not in cache:
            k = 1 + F(j * (TOTAL-j), (TOTAL-2*j)**2)
            cache[j] = verify(k, F(11*TOTAL, a))[0]
        return cache[j]

    def edge(outside):
        inside = 486179
        check(order(inside) == 18 and order(outside) == 16, "bad initial bracket")
        while abs(inside-outside) > 1:
            mid = (inside+outside)//2
            value = order(mid)
            check(value in (16, 18), (a, mid, value))
            if value == 18:
                inside = mid
            else:
                outside = mid
        check(order(inside) == 18 and order(outside) == 16, "bad final bracket")
        return inside

    return edge(480000), edge(490000)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--lean", help="path to lean, default via lake env")
    args = parser.parse_args()
    inputs, expected = [], []
    for a, pair in EXAMPLES.items():
        lo, hi = endpoints(a)
        check((lo, hi) == pair, (a, lo, hi))
        print(a, "first", lo, "last", hi, "count", hi-lo+1)
        for j, order in ((lo-1, 16), (lo, 18), (hi, 18), (hi+1, 16)):
            row = [str(a), str(j), str(TOTAL-j)]
            inputs.extend(row)
            expected.append(" ".join(row + [str(order)]))
    if args.run:
        lean = [args.lean] if args.lean else ["lake", "env", "lean"]
        result = subprocess.run(lean + ["--run", "MassOrder.lean"] + inputs,
                                capture_output=True, text=True, check=True)
        check(result.stdout.splitlines() == expected, "boundary cases disagree")
        print("Lean calculator matched all 12 boundary cases")


if __name__ == "__main__":
    main()

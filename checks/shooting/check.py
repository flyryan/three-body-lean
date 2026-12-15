"""Check exact WaveRun output and optionally compare the two independent implementations.

This is a consistency check. It never substitutes for the Lean success theorem.
"""

import argparse
from fractions import Fraction as F
from pathlib import Path
import re

SPEEDS = "1 5/4 2 5 10 20 31"
ENERGIES = "-2/3 -1/2 0 1 2 10 319"
CASES = [("p", F(x)) for x in SPEEDS.split()] + [("e", F(x)) for x in ENERGIES.split()]


def require(ok, desc):
    if not ok:
        raise ValueError(desc)


def runs(path, bits, order, rounds, cases):
    rows = {}
    for line in Path(path).read_text().splitlines():
        tag, measure, b, m, n, l, r = line.split()
        require((int(b), int(m), int(n)) == (bits, order, rounds), "wrong settings")
        key = tag, F(measure)
        require(key not in rows, "duplicate row")
        a, d = F(l), F(r)
        require(-F(1, 200000) < a < d < 0, "invalid interval")
        require(all((1 << bits) % v.denominator == 0 for v in (a, d)), "non-dyadic")
        rows[key] = a, d
    require(list(rows) == cases, "wrong test set or labels")
    return rows


def warm(path):
    rows = {}
    for line in Path(path).read_text().splitlines():
        tag, meas, center, radius = line.split()
        key = tag, F(meas)
        require(F(radius) == F(1, 2**31) and key not in rows, "wrong initial radius")
        rows[key] = F(center)-F(radius), F(center)+F(radius)
    require(list(rows) == CASES, "wrong warm data")
    return rows


def reference(path):
    rows = {}
    order = None
    for line in Path(path).read_text().splitlines():
        if line.startswith("order "):
            order = int(line.split()[1])
        elif line.startswith(("p ", "e ")):
            tag, meas, payload = line.split(maxsplit=2)
            key = order, (tag, F(meas))
            require(key not in rows, "duplicate independent row")
            m = re.match(r"^\[(-?[0-9.]+), (-?[0-9.]+)\]", payload)
            require(m, "incorrect reference syntax")
            rows[key] = F(m[1]), F(m[2])
    return rows


def check(args):
    rows = [(6, runs(args.six, 192, 6, 6, CASES)), (8, runs(args.eight, 192, 8, 6, CASES))]
    if args.ten:
        rows.append((10, runs(args.ten, 224, 10, 6, CASES[:1])))
    if args.twelve:
        rows.append((12, runs(args.twelve, 240, 12, 7, CASES[:1])))
    prior = warm(args.warm) if args.warm else {k: (-F(1, 200000), F(0)) for k in CASES}
    refs = reference(args.cross) if args.cross else {}
    if args.high:
        refs.update(reference(args.high))
    matched = 0
    for n, data in rows:
        for key, (l, r) in data.items():
            lo, hi = prior[key]
            require(lo < l < r < hi, f"not nested {n} {key}")
            prior[key] = l, r
            if (args.cross and n < 12) or (args.high and n == 12):
                a, b = refs[n, key]
                require(max(l, a) <= min(r, b), f"disjoint at {n} {key}")
                matched += 1
            bits = int(1/(r-l)).bit_length()-1
            require(F(1, 2**(bits+1)) < r-l <= F(1, 2**bits), "bit count")
            print(n, key[0], key[1], "width bits >=", bits)
    print(sum(len(d) for _, d in rows), "strict inclusions and", matched, "independent overlaps")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("six")
    ap.add_argument("eight")
    ap.add_argument("--ten")
    ap.add_argument("--twelve")
    ap.add_argument("--warm")
    ap.add_argument("--cross")
    ap.add_argument("--high")
    check(ap.parse_args())

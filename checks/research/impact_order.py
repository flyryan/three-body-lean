"""Independent arithmetic check of MassOrder.lean on positive rational triples.

Run from the project root with Python 3 and the adjacent impact scripts.
In a built Lean project, pass --run to run MassOrder.lean and compare
all output rows. Use --lean lean in an environment with LEAN_PATH set.

This is a cross-check, not part of the proof. It uses the same polynomials
P3 to P8 as the theorem. It solves the two linear equations directly,
interpolates the degree-ten polynomial in the Bernstein basis, and uses
rational subdivision instead of signed Euclidean remainders. It reports
failure on an unresolved sign. In particular, it is not intended to decide
all cases of equality. The Lean program handles equality as well.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial
import subprocess

from impact_twenty import Box, check, read_rows


def linear(k, r, t):
    # a=mean squared coordinate, N=other squared coordinate divided by t.
    ca, cn, u = 150*t - 36, t*(50*t - 36), r - 1 + 30*t
    da, dn, v = 525*k*t - 125, t*(525*k*t - 375) - 63, 225*k*t - 75
    return ca*dn - cn*da, u*dn - cn*v, ca*v - u*da


def cleared(k, r, t):
    d, a, n = linear(k, r, t)
    return 278784*a*d*t*(4*k*t-3*t)**3 - 25*(n*r)**2


def bernstein(k, r):
    # Interpolate (1+x)^10 f(x/(16(1+x))) in the falling factorial basis.
    vals = [(1+i)**10 * cleared(k, r, F(i, 16*(1+i))) for i in range(11)]
    row, v = [F(0)]*11, [F(1)]
    for j in range(11):
        for i, a in enumerate(v):
            row[i] += vals[0]*a/factorial(j)
        v = [a-j*b for a,b in zip([0]+v, v+[0])]
        vals = [b-a for a,b in zip(vals, vals[1:])]
    check(row[10] == cleared(k, r, F(1, 16)), "interpolation")
    return [x/comb(10, i) for i, x in enumerate(row)]


def split(row):
    left, right = [row[0]], [row[-1]]
    while len(row) > 1:
        row = [(a+b)/2 for a,b in zip(row, row[1:])]
        left.append(row[0])
        right.append(row[-1])
    return left, right[::-1]


def decide(k, r, t):
    d, a, n = linear(k, r, t)
    if d.l <= 0:
        return None
    a, n = a/d, n/d
    narrow = F(1,36) - a - t*n
    if min(a.r, n.r, narrow.r) <= 0:
        return 16
    if min(a.l, n.l, narrow.l) <= 0:
        return None
    p = read_rows(a, n, t, k*t, Box)
    pace = p(3)*F(1,7082460)
    capacity = pace**2 - (1+r/11)**2 * ((k-1)*t)**2 * a*t*n
    if min(pace.r, capacity.r) < 0:
        return 16
    if min(pace.l, capacity.l) < 0:
        return None
    if p(8).misses() and (p(4)*p(7)-p(5)*p(6)).misses():
        return 18
    return None


def verify(k, r):
    counts, depth = Counter(), 0

    def visit(lo, hi, row, h):
        nonlocal depth
        depth = max(depth, h)
        check(h < 240, ("unresolved", k, r, lo, hi))
        check(any(row), "identically zero polynomial")
        if min(row) >= 0 or max(row) <= 0:
            return 16
        # A strict sign change gives existence; uniform interval tests
        # bound every root in the interval, including any multiple ones.
        if row[0]*row[-1] < 0:
            res = decide(k, r, Box(lo, hi))
            if res is not None:
                counts[res] += 1
                return res
        mid = (lo+hi)/2
        left, right = split(row)
        check(left[-1] == cleared(k, r, mid), "de Casteljau transform")
        at = 16
        if not left[-1]:
            at = decide(k, r, Box(mid))
            check(at is not None, "unresolved dyadic zero")
            counts[at] += 1
        return max(at, visit(lo, mid, left, h+1), visit(mid, hi, right, h+1))

    answer = visit(F(0), F(1,16), bernstein(k, r), 0)
    return answer, counts, depth


def cases():
    yield from (" ".join(map(str,t)) for t in permutations((7000,41,59)))
    yield from ["3 4 5", "36 77 85", "1000000 1 1", "11 1/3 2/3", "12 1/3 2/3",
                "59269/1000 41/100 59/100", "59.270 0.41 0.59",
                "81.040 0.41 0.59", "81041/1000 41/100 59/100"]
    for (b,c) in ((1,4),(2,3),(3,5),(41,59),(23,27),(499,501)):
        for s in (18,42,58,85,170,600):
            yield f"{s*(b+c)} {b} {c}"


def suite():
    seen, expected, regions, depth = {}, [], Counter(), 0
    for arg in cases():
        masses = list(map(F, arg.split()))
        a,b,c = sorted(masses, reverse=True)
        if b == c:
            result = 16
        else:
            key = (1+b*c/(b-c)**2, 11*(b+c)/a)
            if key not in seen:
                result, count, d = verify(*key)
                seen[key] = result
                regions.update(count)
                depth = max(depth, d)
            result = seen[key]
        expected.append(" ".join(map(str, masses+[result])))
    print(f"{len(seen)} distinct polynomial checks, deepest split {depth}, "
          f"{sum(regions.values())} intervals containing roots")
    print(f"{len(expected)} triples, orders {dict(Counter(row.split()[-1] for row in expected))}")
    return expected


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--lean", default=None, help="path to lean, default via lake env")
    parser.add_argument("--show", action="store_true")
    args = parser.parse_args()
    expected = suite()
    if args.show:
        print(*expected, sep="\n")
    if args.run:
        cmd = ([args.lean] if args.lean else ["lake", "env", "lean"]) + ["--run", "MassOrder.lean"]
        out = subprocess.run(cmd + " ".join(cases()).split(), capture_output=True, text=True)
        check(out.returncode == 0, (out.stderr+out.stdout)[-800:])
        actual = out.stdout.splitlines()
        check(len(actual) == len(expected), ("row count", len(actual), len(expected)))
        for a,b in zip(actual, expected):
            check(a == b, (a,b))
        print(f"Lean runtime matched all {len(expected)} triples")
    check([int(s.split()[-1]) for s in expected[:15]] == [18]*6+[16]*5+[18]*4,
          "regression in permutations, named examples or box endpoints")


if __name__ == "__main__":
    main()

"""Cross-check the entire signed-spin forward and inverse batch.

The independent evaluator uses the original harmonic recurrence in Python. It
aggregates the launch polynomial, combines a derivative majorant with outward
dyadic arithmetic, and intersects successive inverse enclosures. The Lean
runner validates a residual and uses its own signed interval arithmetic.
Overlap is a consistency check, not an additional kernel proof.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "shooting"))
import bracket as B
from homology import Q, check

CASES = [("p", F(x)) for x in "1 5/4 2 5 10 20 31".split()]
CASES += [("e", F(x)) for x in "-2/3 -1/2 0 1 2 10 319".split()]
ARGS = "f -1 -1 100000 f 1 1 100000 f 0 0 1 f -1805 -1805 1000000000 f -1804 -1803 1000000000 i -1 -1 200000 i 0 0 1 i 1 1 200000 i -1 -1 1000000 i 1 1 1000000 i -1 1 1000000 f -1 0 100000 f 1 1 357137 i -1 -1 1000000000000 i 1 1 1000000000000 i -1 -1 10000000000000000000000".split()
PROBES = [(ty, F(int(l),int(d)), F(int(h),int(d)))
          for ty, l, h, d in zip(*([iter(ARGS)]*4))]


def q(v):
    return Q(v.numerator, v.denominator)


def bounds(lo, hi):
    return B.exact(q(lo))[0], B.exact(q(hi))[1]


def check_batch(data, weights, poly, order, kind, measure):
    z = q(measure)
    x = bounds(F(-1, 100000), F(1, 100000))
    speed = (lambda u: B.exact(z)) if kind == "p" else (lambda u: B.energy_speed(z,u))
    pl, ph = (Q(j, B.SCALE) for j in speed(x))
    cost = B.error(weights, pl, ph)
    radius = B.exact(cost)[1]

    def drift(u):
        return B.add(B.evaluate(poly, u, speed(u)), (-radius, radius))

    def inverse(y):
        a, b = x
        for _ in range(16):
            l, h = B.add(y, B.neg(drift((a,b))))
            a, b = max(a,l), min(b,h)
            check(a <= b, "empty inverse intersection")
        return a, b

    minimum = 10**6
    for typ, lo, hi in PROBES:
        key = kind, measure, typ, lo, hi
        a, b = data[key]
        y = bounds(lo, hi)
        raw = inverse(y) if typ == "i" else B.add(y, drift(y))
        c, d = (F(j,B.SCALE) for j in raw)
        check(max(a,c) <= min(b,d), "disjoint intervals at " + str(key))
        if lo == hi:
            minimum = min(minimum, int(1/(b-a)).bit_length()-1)
            check(b-a < F(1, 2**({6:34, 8:39, 12:80}[order])), "wide enclosure")
        # The shift from the initial value is bounded by integrated torque.
        check(lo - F(1,200000) <= b and a <= hi + F(1,200000), "wrong physical scale")
    print(kind,measure,order,len(PROBES),"overlaps, point width bits >=",minimum, flush=True)


def read(file, settings, cases):
    data = {}
    bits, order, rounds = settings
    for line in Path(file).read_text().splitlines():
        mode, par, n, N, i, way, left, right, l, h = line.split()
        check((int(n), int(N), int(i)) == settings, "wrong run")
        key = (mode, F(par), way, F(left), F(right))
        check(key not in data, "duplicate input")
        low, high = F(l), F(h)
        check(low < high, "reversed output")
        check(all(2**bits % x.denominator == 0 for x in (low, high)), "non-dyadic")
        data[key] = low, high
    check(list(data) == [p+z for p in cases for z in PROBES], "wrong query list")
    return data


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("log", type=Path)
    ap.add_argument("order", type=int, choices=[6,8,12])
    ap.add_argument("--one", action="store_true")
    ap.add_argument("--earlier", type=Path)
    args = ap.parse_args()
    N = args.order
    settings = (240,N,7) if N==12 else (192,N,6)
    cases = CASES[:1] if args.one else CASES
    data = read(args.log, settings, cases)
    terms = B.generate(N)
    weights, poly = B.majorant(terms), B.launch_terms(terms)
    print("order",N,"terms",sum(map(len,terms)),"launch terms",len(poly))
    for mode,par in cases:
        check_batch(data,weights,poly,N,mode,par)
    print(len(data),"consistent forward/inverse intervals")
    if args.earlier:
        prev = read(args.earlier,(192,{8:6,12:8}[N],6),CASES)
        for key,(l,r) in data.items():
            a,b = prev[key]
            check(a < l and r < b, "not strictly nested at "+str(key))
        print(len(data),"strictly nested in previous intervals")


if __name__ == "__main__":
    main()

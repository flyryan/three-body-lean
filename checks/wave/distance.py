"""Independently check both signed launches for a limiting gap or gap interval.

Run with a WaveDistance text transcript. Uses the separate Python harmonic
expansion, a derivative majorant and directed integer arithmetic. This tests
implementation agreement. The universal inverse theorem is in Lean.
"""
from argparse import ArgumentParser
from pathlib import Path
from probe import B, F, Q, CASES, q, check, bounds

GAPS = {
    6: "1 1 160000000000 1 1 1000000000000 1 2 1000000000000000000 1 1 1000000000000000000 1 1 72057594037927936",
    8: "1 1 160000000000 1 1 1000000000000 1 2 1000000000000000000 1 1 1000000000000000000 1 1 1000000000000000000000000 1 1 72057594037927936",
    12: "1 1 160000000000 1 1 1000000000000 1 2 1000000000000000000 1 1 1000000000000000000 1 1 1000000000000000000000000 1 1 72057594037927936 1 1 100000000000000000000000000000000 1 1 10000000000000000000000000000000000000000 1 1 100000000000000000000000000000000000000000000 1 1 1000000000000000000000000000000000000000000000000 1 1 100000000000000000000000000000000000000000000000000",
}


def trials(N):
    return [(F(int(l), int(d)), F(int(h), int(d)))
            for l, h, d in zip(*([iter(GAPS[N].split())]*3))]


def read(log, order):
    bits, rounds = (240,7) if order == 12 else (192,6)
    cases = CASES[:1] if order == 12 else CASES
    data = {}
    for line in Path(log).read_text().splitlines():
        kind, value, n, N, i, lo, hi, a, b, c, d = line.split()
        check((int(n),int(N),int(i)) == (bits,order,rounds), "wrong run")
        key = kind, F(value), F(lo), F(hi)
        check(key not in data, "duplicate key")
        r, s, t, u = map(F, (a,b,c,d))
        check(-F(1,10**5) <= r < s < t < u <= F(1,10**5), "branch order")
        check(all((1<<bits) % y.denominator == 0 for y in (r,s,t,u)), "non-dyadic")
        data[key] = (r,s),(t,u)
    check(list(data) == [p+x for p in cases for x in trials(order)], "wrong query list")
    return data, cases


def audit(data, weights, poly, order, kind, par):
    dom = bounds(-F(1,10**5), F(1,10**5))
    speed = (lambda u: B.exact(q(par))) if kind == "p" else (lambda u: B.energy_speed(q(par),u))
    pl, ph = (Q(j, B.SCALE) for j in speed(dom))
    rem = B.exact(B.error(weights, pl, ph))[1]
    dh = F(53, 10**7)
    h = bounds(-2-dh, -2+dh)

    def inverse(y):
        a, b = dom
        for _ in range(16):
            drift = B.evaluate(poly,(a,b),speed((a,b)))
            left, right = B.add(B.add(y, B.neg(drift)), (-rem,rem))
            a, b = max(a,left), min(b,right)
            check(a <= b, "empty inverse")
        return F(a,B.SCALE), F(b,B.SCALE)

    tight, bits = 0, 10**6
    for lo,hi in trials(order):
        r = bounds(lo, hi)
        root = B.sqrt(B.mult(r, B.add(B.exact(4),B.times(B.exact(2),h,r))))
        key = kind,par,lo,hi
        for (a,b),y in zip(data[key], (B.neg(root),root)):
            l,u = inverse(y)
            check(max(l,a) <= min(b,u), "disjoint branch at " + str(key))
            if lo == hi:
                bits = min(bits, int(1/(b-a)).bit_length()-1)
                if 10**4 * (b-a)**2 <= lo:
                    tight += 1
        (a,b),(c,d) = data[key]
        # Exact secant law for signed sqrt(length). With distances >= lo,
        # the two true launch speeds are separated by >= 4 sqrt(lo) / 1.008.
        check((126*(d-a))**2 >= 500**2*lo, "insufficient spread")
        check((124*(c-b))**2 <= 500**2*hi, "excessive spread")
    print(kind,par,order,2*len(trials(order)),"overlaps, point width bits >=",bits,
          "relative rounding tests passed",tight, flush=True)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("log", type=Path)
    ap.add_argument("order", type=int, choices=[6,8,12])
    ap.add_argument("--earlier", type=Path)
    args = ap.parse_args()
    n = args.order
    data, cases = read(args.log, n)
    expansion = B.generate(n)
    weights, poly = B.majorant(expansion), B.launch_terms(expansion)
    print("order",n,"terms",sum(map(len,expansion)),"launch terms",len(poly))
    for k,p in cases:
        audit(data,weights,poly,n,k,p)
    print(2*len(data),"consistent launch intervals")
    if args.earlier:
        old,_ = read(args.earlier,{8:6,12:8}[n])
        shared = data.keys() & old.keys()
        for key in shared:
            for (a,b),(l,r) in zip(old[key], data[key]):
                check(a < l and r < b, "not nested at "+str(key))
        print(2*len(shared),"strictly nested in previous intervals")


if __name__ == "__main__":
    main()

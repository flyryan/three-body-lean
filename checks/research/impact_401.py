#!/usr/bin/env python3
"""Cross-check the polynomial data for the optimal mass ratio.

Run with python-flint and the adjacent impact scripts. Give the directory
containing the five integer lists as the argument. The script locates the
original Lean definition of P3 via impact_twenty and impact_ledger.

The main test uses the original squared speed equation and its tangent
determinant, before introducing a free support parameter. For each row H
after clearing denominators, P(n) and H(n) are both divisible by m_n for
15,000 negative n. Thus the integer resultant Res(P,H) is a multiple of
lcm(m_n). Hadamard bounds it strictly below that lcm, so it vanishes.
Irreducibility of P (reduction modulo 1733) proves the exact identities.
No probabilistic extrapolation from the sample values is required.

This external calculation checks the proposed coordinates and input data.
Lean establishes the connection to the global physical optimum separately.
"""
import argparse
from pathlib import Path

import flint as fl
from impact_twenty import read_rows


def ensure(cond, why):
    if not cond:
        raise ValueError(why)


def read(folder, name):
    source = (folder / f"SpaceRarityJoin{name}.lean").read_text(encoding="utf-8")
    body = source.split(f"def {name} : Place.Strip.Row := [", 1)[1].split("]", 1)[0]
    terms = [int(c.strip(), 0) for c in body.split(",")]
    ensure(len(terms) == 401 + (name == "P"), "bad row " + name)
    return fl.fmpz_poly(terms)


def read_all(folder):
    return [read(folder, name) for name in "PUVWS"]


def homogeneous():
    ring = fl.fmpz_mpoly_ctx.get(("a", "n", "t", "d"))
    # Parse the auxiliary row P3 afresh from the contact calculation.
    row = read_rows(*ring.gens(), int)(3)
    terms = tuple((tuple(map(int, e)), int(c)) for e, c in row.terms())
    ensure(all(i+j <= 2 for (i, j, t, d), c in terms), "P3 degree")
    return terms


def evaluate(terms, a, n, t, d, z):
    tt = t*t
    pp = (1, t, tt, tt*t, tt*tt)
    dd = (1, d)
    c = {}
    for (i, j, k, l), v in terms:
        c[i, j] = c.get((i, j), 0) + v*pp[k]*dd[l]
    return (z*(z*c[0, 0]+n*c[0, 1]+a*c[1, 0]) +
            a*(a*c[2, 0]+n*c[1, 1])+n*n*c[0, 2])


def equations(terms, r, t, d, w):
    ca, cn, b = 150*t-36, t*(50*t-36), r-1+30*t
    da, dn, c = 525*d-125, t*(525*d-375)-63, 225*d-75
    z, a, n = ca*dn-cn*da, b*dn-cn*c, ca*c-b*da
    length = 4*d-3*t
    speed = evaluate(terms, a, n, t, d, z)
    first = 278784*a*z*t*length**3 - 25*(n*r)**2
    angular = w*w*length*z - n
    signed = 5808*length*speed - 5*7082460*(d-t)*r*(11+r)*w*n*z
    second = 121*speed**2 - (7082460*(d-t)*(11+r)*z)**2*a*t*n
    return first, angular, signed, second


class Tangent:
    __slots__ = ("v", "t", "d")

    def __init__(self, v, t=0, d=0):
        self.v, self.t, self.d = v, t, d

    def __neg__(self):
        return Tangent(-self.v, -self.t, -self.d)

    def __add__(self, y):
        if isinstance(y, Tangent):
            return Tangent(self.v+y.v, self.t+y.t, self.d+y.d)
        return Tangent(self.v+y, self.t, self.d)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if isinstance(y, Tangent):
            return Tangent(self.v*y.v, self.t*y.v+self.v*y.t, self.d*y.v+self.v*y.d)
        return Tangent(self.v*y, self.t*y, self.d*y)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n == 2:
            return self*self
        if n == 3:
            return self*self*self
        raise ValueError("unexpected power")


def relations(terms, r, t, d, w):
    f, a, b, g = equations(terms, Tangent(r), Tangent(t, 1), Tangent(d, 0, 1), Tangent(w))
    return f.v, a.v, b.v, g.v, f.t*g.d-f.d*g.t


def test_point(terms, polys, x):
    p, u, v, h, s = polys
    modulus = abs(p(x))
    denominator = h(x)
    common = modulus.gcd(denominator)
    while common != 1:
        modulus //= common
        common = modulus.gcd(common)
    ensure(modulus > 1, "degenerate specialization")
    ring = Residue
    ring.modulus = modulus
    inv = ring(pow(denominator, -1, modulus))
    rows = relations(terms, ring(x), ring(u(x))*inv, ring(v(x))*inv, ring(s(x))*inv)
    ensure(all(z.v == 0 for z in rows), f"critical relations fail at {x}")
    return modulus


def bit_cost(terms, polys):
    variables = fl.fmpz_mpoly_ctx.get(("r", "t", "d", "w")).gens()
    f, a, b, g = equations(terms, *variables)
    j = f.derivative(1)*g.derivative(2)-f.derivative(2)*g.derivative(1)
    tests = (f, a, b, g, j)
    ensure(tests == relations(terms, *variables), "incorrect differentiation")
    p = polys[0]
    order = p.degree()
    height = max(sum(map(abs, x)).bit_length() for x in polys[1:])
    width = max(x.degree() for x in polys[1:])
    log_p = sum(map(abs, p)).bit_length()
    costs = []
    for row in tests:
        # Multiply the substitution by the common denominator to the total
        # degree in t,d,w. Use the coefficient 1-norm to bound the 2-norm.
        degree = max(int(i+j+k) for (r,i,j,k), _ in row.terms())
        n = int(row.degrees()[0]) + width*degree
        log_a = sum(map(abs, row.coeffs())).bit_length() + height*degree
        costs.append(n*log_p + order*log_a)
    return costs


# A direct quotient ring. All moduli here may be composite. Using fmpz_mod
# contexts for these large, varying integers can trigger primality tests.
class Residue:
    __slots__ = ("v",)

    def __init__(self, x):
        self.v = x % self.modulus

    def __add__(self, other):
        return Residue(self.v + (other.v if isinstance(other, Residue) else other))

    __radd__ = __add__

    def __neg__(self):
        return Residue(-self.v)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        return Residue(self.v * (other.v if isinstance(other, Residue) else other))

    __rmul__ = __mul__


def lcm(xs):
    while len(xs) > 1:
        pairs = [a.lcm(b) for a, b in zip(xs[::2], xs[1::2])]
        xs = pairs+xs[-1:] if len(xs)%2 else pairs
    return xs[0]


def verify_identities(terms, polys):
    bounds = bit_cost(terms, polys)
    print("Resultant upper exponents", *bounds, flush=True)
    total = []
    for start in range(100000, 115000, 1000):
        total.append(lcm([test_point(terms, polys, -k) for k in range(start, start+1000)]))
    coverage = lcm(total).bit_length()-1
    ensure(coverage > max(bounds), "insufficient lcm")
    print("All five identities verified at 15000 negative integers")
    print("LCM lower exponent", coverage, flush=True)


def isolate(poly, seed):
    # Newton proposes. A fresh dyadic interval checks existence and uniqueness.
    x = fl.arb(seed)
    dp = poly.derivative()
    for _ in range(9):
        x = (x - poly(x)/dp(x)).mid()
    low = (2**770*x).floor().unique_fmpz()
    ensure(low is not None, "indeterminate floor")
    lo, hi = fl.arb((low, -770)), fl.arb((low+1, -770))
    span = fl.arb((2*low+1, -771), (1, -771))
    ensure(poly(lo) < 0 and poly(hi) > 0 and dp(span) > 0, "root not isolated")
    return span


def check_real(terms, polys):
    fl.ctx.prec = 1500
    p, u, v, h, s = map(fl.arb_poly, polys)
    r = isolate(p, "0.94006745")
    other = isolate(p, "1.06005506")
    ensure(0 < r < 1 < other and h(r) > 0, "wrong branches")
    t, d, w = u(r)/h(r), v(r)/h(r), s(r)/h(r)
    ensure(all(z.contains(0) for z in relations(terms, r, t, d, w)), "nonzero residual")
    cells = [(r, 264605465677574), (w, 90938759788113),
             (t, 256230660483), (d, 84025109471666)]
    ensure(all(j < 2**48 * x < j+1 for x,j in cells), "wrong supporting cell")
    delta = 1/(4*d/t-3)
    remote = 1/(4*v(other)/u(other)-3)
    ensure(0 < delta < 1 and remote < 0, "wrong real conjugate signs")
    q, share = 11/r, (1-delta.sqrt())/2
    print("critical q", q.str(125))
    print("smaller share", share.str(85))
    print("imbalance squared at the two roots", delta.str(20), remote.str(20))


def modulo(f, p):
    return fl.nmod_poly([int(v % p) for v in f], p)


def arithmetic(polys):
    p, u, v, h, s = polys
    ensure(p.degree() == 401 and p.content() == 1, "invalid primitive polynomial")
    scale = h.leading_coefficient() // (p.leading_coefficient()*401)
    ensure(scale > 0 and h == p.derivative()*scale, "denominator")
    for prime, expected in [(1733, [401]), (71, [2, 3, 3, 393])]:
        lc, factors = modulo(p, prime).factor()
        pattern = sorted(f.degree() for f, e in factors)
        ensure(pattern == expected and all(e == 1 for f, e in factors), "factorization")
        print("factor degrees", prime, int(lc), *pattern)
    a, b, c = (modulo(f, 43) for f in (p, u, 4*v-3*u))
    ensure([f.degree() for f in (a, b, c)] == [401, 400, 400], "lost leading term")
    lc = int(a.leading_coefficient())
    deriv, num, den = (int(a.resultant(g)) for g in (a.derivative(), b, c))
    ensure((lc, deriv, num, den) == (36, 10, 4, 8), "wrong 43 resultants")
    ensure(pow(deriv*lc, 21, 43) == 1 and pow(num*den, 21, 43) == 42, "characters")
    print("modulo 43 leading term and three resultants", lc, deriv, num, den)


def controls(terms, polys):
    def reject(changed):
        try:
            test_point(terms, changed, -100001)
        except ValueError as exc:
            if str(exc).startswith("critical relations fail"):
                return
            raise
        raise ValueError("missed a changed polynomial")
    for i, f in enumerate(polys):
        for j in (0, 233, f.degree()):
            altered = list(polys)
            altered[i] = fl.fmpz_poly(f)
            altered[i][j] += 2**(j + 1)
            reject(altered)
    p, u, v, h, s = polys
    reject([p, v, u, h, s])
    reject([p, u, v, h, -s])
    print("17 changed inputs rejected")


def main():
    ap = argparse.ArgumentParser(description="Check the critical split and its polynomial")
    ap.add_argument("folder", type=Path, help="directory of SpaceRarityJoin{P,U,V,W,S}.lean")
    ap.add_argument("--quick", action="store_true", help="omit full zero certificates")
    args = ap.parse_args()
    polys = read_all(args.folder)
    terms = homogeneous()
    arithmetic(polys)
    check_real(terms, polys)
    controls(terms, polys)
    if args.quick:
        test_point(terms, polys, -100001)
        print("One integer specialization only. Full proof checks skipped.")
    else:
        verify_identities(terms, polys)


if __name__ == "__main__":
    main()

"""Reconstruct the transition polynomial for light masses 41 and 59.

Run python3 -B checks/research/impact_discriminant.py with SymPy. The script
is optional. The identities are checked entirely within Lean. With
--emit, write the coefficient block to stdout for independent comparison. Use --orbit for the second
block of Frobenius arithmetic.
"""
import argparse

import sympy as s
from sympy.polys.matrices import DomainMatrix

r, t = s.symbols("r t")


def root_test(k):
    d = 2268 - 450*t - 50000*t**2 + 52500*k*t**3
    a = 63 - 63*r - (4215+375*r)*t + (525*k*r+7575*k-7500)*t**2 + 4500*k*t**3
    n = 2575 + 125*r - (525*k*r+7575*k+7500)*t + 18000*k*t**2
    return 278784*(4*k-3)**3*t**4*a*d - 25*n*n*r*r


def row(f):
    return [int(x) for x in reversed(s.Poly(f, r).all_coeffs())]


def matrix(f, n):
    co = list(reversed(s.Poly(f, t).all_coeffs()))
    return [[0]*j + co + [0]*(n-1-j) for j in range(n)]


def identity():
    c, p = s.primitive(root_test(s.Rational(2743, 324)))
    g = s.diff(p, t)
    if c != s.Rational(15625, 688747536):
        raise ValueError("normalization changed")
    # Solve p*u + g*v = q(r) over Z[r]. The column order of this
    # Sylvester system puts the constant on the first row.
    m, n = int(s.degree(p, t)), int(s.degree(g, t))
    rows = matrix(p, n)+matrix(g, m)
    mat = DomainMatrix.from_list_sympy(m+n, m+n, rows).transpose()
    rhs = DomainMatrix.from_list_sympy(m+n, 1, [[int(i == 0)] for i in range(m+n)])
    num, den = mat.solve_den(rhs, method="rref")
    num, den = num.cancel_denom(den)
    q = mat.domain.to_sympy(den)
    if s.LC(q, r) < 0:
        q, num = -q, -num
    scale, factors = s.factor_list(q, r)
    keep = [(y, i) for y, i in factors if s.degree(y, r) == 29]
    if len(keep) != 1 or keep[0][1] != 1:
        raise ValueError(factors)
    transition = keep[0][0]
    rest = s.exquo(q, transition, r)
    if min(row(rest)) < 0 or not any(row(rest)):
        raise ValueError("unexpected positive-root factor")
    blocks = [row(x) for x in num.to_Matrix()]
    forms = dict(test_rows=[row(x) for x in rows[0][:m+1]],
                 left_rows=blocks[:n], right_rows=blocks[n:])
    return forms, row(rest), row(transition), scale, factors


def fmt(z):
    # Preserve leading zeros. At most one large integer per line.
    return "[" + ",\n    ".join(map(str, z)) + "]"


def block(forms, rest, target):
    lines = []
    for name, rows in forms.items():
        lines.append(f"def {name} : Place.Strip.Rows :=\n  [" + ",\n   ".join(map(fmt, rows)) + "]")
    for name, data in (("multiplier", rest), ("transition", target)):
        lines.append(f"def {name} : Place.Strip.Row :=\n  " + fmt(data))
    return "\n\n".join(lines)


def orbit(target, p=151):
    """Certificate of a Frobenius orbit of length 29. No field search in Lean."""
    m = s.Poly(list(reversed(target)), r, modulus=p)
    x = s.Poly(r, r, modulus=p)
    h, z = divmod(x**p, m)
    u, v, d = s.gcdex(z-x, m)
    if d != 1:
        raise ValueError("fixed point")
    powers, quotients = [], []
    here = x**0
    for _ in range(m.degree()-1):
        step, here = divmod(z*here, m)
        powers.append(here)
        quotients.append(step)
    chain = []
    here = x
    for _ in range(m.degree()):
        acc = x-x
        for a in here.all_coeffs():
            acc = (acc*z+int(a)) % m
        here = acc
        chain.append(here)
    if chain[-1] != x:
        raise ValueError("unexpected Frobenius period")

    def raw(a):
        return str([int(c) % p for c in reversed(a.all_coeffs())])

    tables = []
    for name, row_ in (("residues", m), ("imageX", z), ("imageDiv", h),
                       ("bezA", u), ("bezB", v)):
        tables.append(f"def {name} : Place.Strip.Row :=\n  {raw(row_)}")
    for name, mat in (("basisTable", powers), ("quotientTable", quotients), ("traceTable", chain)):
        tables.append(f"def {name} : Place.Strip.Rows :=\n  [" + ",\n   ".join(map(raw, mat)) + "]")
    return "\n\n".join(tables)


def main():
    args = argparse.ArgumentParser()
    args.add_argument("--emit", action="store_true")
    args.add_argument("--orbit", action="store_true")
    opts = args.parse_args()
    forms, rest, target, scale, factors = identity()
    if opts.orbit:
        print(orbit(target))
        return
    if opts.emit:
        print(block(forms, rest, target))
        return
    print("factor degrees and multiplicities", [(s.degree(f, r), i) for f, i in factors])
    print("content", scale)
    for p in (19, 151):
        f = s.Poly(list(reversed(target)), r, modulus=p)
        print("mod", p, "degree", f.degree(), "roots", sum(f.eval(i) == 0 for i in range(p)),
              "irreducible", f.is_irreducible)


if __name__ == "__main__":
    main()

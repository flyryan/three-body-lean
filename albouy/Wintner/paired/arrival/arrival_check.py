#!/usr/bin/env python3
"""Exact checks of the turning-plane construction, using only the standard library.

The inputs are finite test data. The existence theorem uses no output of this file.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def require(test, what):
    if not test:
        raise ArithmeticError(what)


def inverse_cube(v):
    n = sum(t*t for t in v)
    r = Q(isqrt(n.numerator), isqrt(n.denominator))
    require(r > 0 and r*r == n, "nonrational distance")
    return 1/r**3


def force(mass, points, i):
    """All three pair interactions of body i, before any symmetry reduction."""
    a = [Q(0)]*3
    for j, m in enumerate(mass):
        if i == j:
            continue
        dx = [b-c for b, c in zip(points[j], points[i])]
        factor = m*inverse_cube(dx)
        a = [b+factor*c for b, c in zip(a, dx)]
    return tuple(a)


def lift(q):
    r, x, X, y, z = q
    return ((x, 0, 0), (x+r, 0, 0), (X, y, z), (X, -y, -z))


def reduced(a, b, c, q, defect=""):
    r, x, X, y, z = q
    d, e = X-x, X-x-r
    h = inverse_cube((d, y, z))
    k = (-1 if defect == "reverse" else 1)*inverse_cube((e, y, z))
    l = inverse_cube((0, y, z))
    m = a*h+b*k+c*l/(1 if defect == "factor" else 4)
    f = b if defect != "inner" else -b
    return (-(a+b)/r**2+2*c*(e*k-d*h), f/r**2+2*c*d*h,
            -a*d*h-b*e*k, -y*m, -z*m)


def forces():
    tested = 0
    masses = [(1, 1, 1), (1, 2, 3), (9, 2, 1), (1, 19, 4), (1, 1, 101)]
    for abc, G, r, (lo, hi), (j, k) in product(
            masses, [Q(1), Q(7, 19)], [Q(1, 2), Q(11, 3)],
            [(Q(1, 2), Q(1)), (Q(2, 3), Q(9, 5)), (Q(3), Q(4))],
            [(0, 1), (1, 0), (3, 4), (-5, 12)]):
        a, b, c = (G*n for n in abc)
        # For a common transverse length w the two axial offsets w*(1-t²)/(2t)
        # have rational hypotenuses. Choose the scale to get the desired gap r.
        front, back = ((1-t*t)/(2*t) for t in (lo, hi))
        w = r/(front-back)
        v = w/isqrt(j*j+k*k)
        x = Q(7, 11)
        q = (r, x, x+w*front, j*v, k*v)
        p = lift(q)
        m = (a, b, c, c)
        test = tuple(force(m, p, i) for i in range(4))
        require(test == lift(reduced(a, b, c, q)), "Cartesian force")
        for dim in range(3):
            require(sum(m[i]*row[dim] for i, row in enumerate(test)) == 0, "center")
        for err in ("factor", "inner", "reverse"):
            require(test != lift(reduced(a, b, c, q, err)), err)
        tested += 1
    return tested


def derivative():
    # The numerator of d[u/(u²+w²)^(3/2)]/du is w²-2u².
    tested = 0
    for a, b, K, u in product([1, 3, 11], [1, 2, 7], [Q(1, 3), Q(3)], [Q(1), Q(5, 8)]):
        d, e = b*K/(a+b), b*K/(a+b)-K
        require(a*d+b*e == 0, "transverse cancellation")
        require(a*d-b*e != 0, "wrong offset sign")
        for square, cancels in [(2*u*u, True), (u*u, False), (3*u*u, False)]:
            value = (e-d)*(square-2*u*u)
            require((value == 0) == cancels, "angle condition")
            tested += 1
    return tested


def kernel():
    # With s=t^(-1/6), input s^n gives the remainder
    # 36 t^(-(n+3)/6)/((n+3)(n+9)). Its second derivative must be s^(n+15).
    for n in range(100):
        r = Q(n+3, 6)
        scale = Q(36, (n+3)*(n+9))
        require(r*(r+1)*scale == 1 and 6*(r+2) == n+15, "weighted integral")
        require(r*(r+1)*Q(36, (n+3)*(n+8)) != 1, "wrong integral weight")
    require(Q(202, 100)*Q(100, 99)**4*Q(2, 9) < Q(19, 40), "inner secant")
    require(Q(36, 27)*(Q(19, 40)+Q(1, 40)) == Q(2, 3), "contraction")
    return 100


if __name__ == "__main__":
    count = forces()
    print(f"PASS {count} Cartesian force comparisons and {3*count} rejected changes")
    print(f"PASS {derivative()} angle tests, {kernel()} integral weights and both bounds")

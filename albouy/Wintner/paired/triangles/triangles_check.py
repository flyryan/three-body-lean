#!/usr/bin/env python3
"""Optional exact checks for the reflection construction and both force expansions.

Run with Python 3.10 or later. None of these finite checks enters the Lean proof.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def check(test, label):
    if not test:
        raise ArithmeticError(label)


def scale(s, x):
    return tuple(s*t for t in x)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def inv_cube(x):
    squared = sum(t*t for t in x)
    radius = Q(isqrt(squared.numerator), isqrt(squared.denominator))
    check(radius > 0 and radius**2 == squared, "every sample distance must be rational")
    return 1/radius**3


def direct(m, q):
    # Visit each unordered pair once and apply both accelerations.
    out = [(0, 0, 0)]*4
    for j in range(4):
        for i in range(j):
            v = add(q[j], scale(-1, q[i]))
            f = scale(inv_cube(v), v)
            out[i] = add(out[i], scale(m[j], f))
            out[j] = add(out[j], scale(-m[i], f))
    return tuple(out)


def place(lam, r, X, y, z):
    return ((-r/2, -lam*y, -lam*z), (r/2, -lam*y, -lam*z),
            (X, (1-lam)*y, (1-lam)*z), (-X, (1-lam)*y, (1-lam)*z))


def axial(t):
    # With transverse length one, the distance is (1+t^2)/(2t).
    return (1-t**2)/(2*t)


def reflection():
    count = 0
    for a, c, w, t, b, (y0, z0) in product(
            (Q(1), Q(7, 5), Q(17)), (Q(2, 9), Q(1), Q(10)),
            (Q(1, 3), Q(5)), (Q(1, 6), Q(1, 4), Q(1, 3)),
            (Q(1, 2), Q(1), Q(3, 2), Q(2)),
            ((3, 4), (-4, 3), (-3, -4), (4, -3))):
        y, z = w*y0/5, w*z0/5
        u, v = w*axial(t), w*axial(b)
        r, X = u-v, (u+v)/2
        lam = c/(a+c)
        q = place(lam, r, X, y, z)
        h, k = inv_cube((u, y, z)), inv_cube((v, y, z))
        rr = -2*a/r**2+2*c*(v*k-u*h)
        xx = -a*(u*h+v*k)-c/(4*X**2)
        S = -(a+c)*(h+k)
        actual = direct((a, a, c, c), q)
        check(place(lam, rr, xx, S*y, S*z) == actual, "reflection force")
        check(r > 0 and X > 0 and 2*r*X > 0, "distinct parallel pair edges")
        check(place(lam, rr+4*a/r**2, xx, S*y, S*z) != actual, "wrong slow sign")
        check(place(lam, rr, xx-3*c/(4*X**2), S*y, S*z) != actual, "missing quarter")
        check(place(lam+Q(1, 64), rr, xx, S*y, S*z) != actual, "wrong center")
        count += 1
    print(count, "reflected configurations,", 3*count, "deliberate force errors rejected")


def expansion():
    count = 0
    for K, beta, W, log_t, s, h in product(
            (Q(1, 2), Q(1), Q(3)),
            (Q(0), Q(1, 3), Q(1, 2), Q(99, 100)),
            ((2, 3, -4, 5, -6), (-3, 1, 0, 0, 0), (0, 0, 0, 0, 0)),
            (-1, 0, 3, 21), (Q(1, 10), Q(1, 100)), (-1, Q(1, 3), 1)):
        # beta=0 tests the reflection. Otherwise beta is the inner mass share.
        # log_t is treated as a formal variable independent of s.
        A = (K, -beta*K, 0, 0, 0)
        D = scale(-2*K**2/9, A)
        C = scale(-3*W[0]/(5*K), A)
        L = scale(Q(9, 4), add(W, scale(Q(5, 3), C)))
        check(L[0] == 0, "constant correction")
        delay = add(scale(log_t, C), L)
        acc = add(scale(Q(4, 9), delay), scale(Q(-5, 3), C))
        expected = add(W, scale(-2*delay[0]/K**3, D))
        check(acc == expected, "first-order matching")
        omega = K+s**6*delay[0]
        shifted = omega+s**7*h
        check(abs(omega-K) <= K/200 and s**7 <= K/200, "radius")
        gain = -h*(2*omega+s**7*h)/(omega*shifted)**2
        bias = s**5*delay[0]**2*(3*K+2*s**6*delay[0])/(K**3*omega**2)
        split = K**-2-2*s**6*delay[0]/K**3+s**7*(gain+bias)
        check(split == shifted**-2, "nonlinear remainder")
        count += 1
    check(Q(4, 9)*Q(100, 99)**3 < Q(19, 40), "inverse square bound")
    for n in range(128):
        # Differentiate 36 s^(3+n)/((3+n)(9+n)) twice in t, s=t^(-1/6).
        a = -Q(n+3, 6)
        check(Q(36, (n+3)*(n+9))*a*(a-1) == 1, "weighted integral")
    print(count, "matching and remainder checks, 128 monomials")


if __name__ == "__main__":
    reflection()
    expansion()

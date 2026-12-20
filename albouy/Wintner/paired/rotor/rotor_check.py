#!/usr/bin/env python3
"""Independent arithmetic checks for Angular momentum on a turning plane.

Use Python 3.10+ with the standard library. All tested configurations have
rational distances. No trajectories or asymptotic limits are inferred from
these snapshots. The Lean proof uses no data produced by this program.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import isqrt

counts = Counter()


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)
    counts[name] += 1


def scale(k, x):
    return tuple(k * a for a in x)


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def cross(u, v):
    a, b, c = u
    d, e, f = v
    return b*f-c*e, c*d-a*f, a*e-b*d


def length(x):
    a = Q(dot(x, x))
    r = Q(isqrt(a.numerator), isqrt(a.denominator))
    if r*r != a or not r:
        raise ArithmeticError("expected a nonzero rational length")
    return r


def frame(axis):
    def reflect(x):
        return sub(x, scale(Q(2*dot(axis, x), dot(axis, axis)), axis))
    d, f = reflect((1, 0, 0)), reflect((0, 1, 0))
    return d, f, cross(d, f)


def angular(m, x, v):
    def center(z):
        return scale(1/sum(m), add(*(scale(a, b) for a, b in zip(m, z))))
    p, w = center(x), center(v)
    return add(*(scale(a, cross(sub(b, p), sub(c, w)))
                 for a, b, c in zip(m, x, v)))


def law(g, m, x):
    # Direct pairwise sums. No symmetry assumptions used.
    def accel(i):
        terms = []
        for j in range(4):
            if i != j:
                r = sub(x[j], x[i])
                terms.append(scale(g*m[j]/length(r)**3, r))
        return add(*terms)
    return tuple(map(accel, range(4)))


def test(axis, mirror, axials, shape, sign, boost):
    d, f, n = frame(axis)
    A, B, C = map(Q, axials)
    m = A, (A if mirror else B), C, C
    a, b, r = shape  # a² + b² and a² + b² + r² both squares
    g = Q(7, 3)
    s = r
    y = add(scale(a, f), scale(b, n))
    u = add(scale(-sign*2, f), scale(sign*3, n))
    r1, s1 = Q(-3, 7), Q(5, 8)

    def row(t, R, S, Y):
        return (t, add(t, scale(R, d)), add(t, scale(S, d), Y),
                add(t, scale(R-S, d), Y) if mirror
                else sub(add(t, scale(S, d)), Y))

    x = row((7, 11, -4), r, s, y)
    v = row(boost, r1, s1, u)
    X = angular(m, x, v)
    E = sub(x[2], x[0])
    U = sub(v[2], v[0])
    W = cross(d, E)
    J = dot(W, U)
    mu = 2*A*C/(A+C) if mirror else 2*C
    check(J == sign*(3*a+2*b) and J != 0, "oriented areas")
    check(X == scale(mu*J, d), "barycentric momenta")
    check(X != scale(-mu*J, d) and X != scale(2*mu*J, d),
          "wrong signs and factors rejected")
    for perm in permutations(range(4)):
        def reorder(z):
            return tuple(z[i] for i in perm)
        check(angular(reorder(m), reorder(x), reorder(v)) == X,
              "mass-preserving relabelings")
    acc = law(g, m, x)
    check(dot(W, sub(acc[2], acc[0])) == 0, "area derivatives")
    check(angular(m, x, acc) == (0, 0, 0), "Newton torques")
    check(dot(cross(sub(x[1], x[0]), E), U) == r*J,
          "instantaneous determinants")
    R = length(W)
    N = scale(1/R, W)
    W1 = cross(d, U)
    N1 = scale(1/R, sub(W1, scale(dot(W1, N), N)))
    check(N1 == scale(J/R**2, cross(d, N)) and dot(N, N1) == 0,
          "normal derivatives")
    check(N1 != scale(J/R**2, cross(N, d)), "reversed tangent rejected")

    for h in (Q(-5, 9), Q(7, 2)):
        y = tuple(scale(h, z) for z in x)
        v1 = tuple(scale(h/abs(h), z) for z in v)
        check(angular(m, y, v1) == scale(abs(h), X), "scaled momenta")
        new = law(g, m, y)
        old = law(g/abs(h), m, x)
        check(new == tuple(scale(h/abs(h)**2, z) for z in old),
              "signed space and time scalings")
        check(new != tuple(scale(h/abs(h)**2, z) for z in acc),
              "unadjusted gravity rejected")
        if h < 0:
            check(new != tuple(scale(1/abs(h), z) for z in old),
                  "lost scaling sign rejected")


if __name__ == "__main__":
    for trial in product([(1, 2, -3), (-4, 1, 2), (2, -7, 1)],
                         [False, True], [(1, 2, 3), (7, 5, 1), (5, 5, 5)],
                         [(3, 4, 12), (5, 12, -84), (7, 24, 60)],
                         [-1, 1], [(0, 0, 0), (4, 7, -13)]):
        test(*trial)
    print("PASS", dict(counts))

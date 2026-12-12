"""Real degree-20 exclusion for binaries and a degree-19 matching pair.

All tensor entries and bisections are exact integers. Floats in this code
only choose a coordinate for the next split or display a bound.
"""

import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp
from sympy import Rational as Q

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_binary_uniqueness as proof
from verify_binary_uniqueness import A, B, J, L, S, Z, p, q

X, U, G = sp.symbols("X U G")


def specialize(d, ze, we):
    zd = ze.subs(B, S - A)
    w = we.subs({p: 0, q: 0, Z: ze}).subs(proof.t, J - A * L**2).subs(B, S - A)
    numerator = sp.cancel(w * A * (S - A))
    sp.Poly(numerator, L, J, S, A, domain=sp.QQ)
    equations = [d[i].subs({p: 0, q: 0}) for i in (0, 18, 20)]
    return zd, numerator, equations


def integer_poly(v, axes):
    polynomial = sp.Poly(sp.expand(v), *axes, domain=sp.QQ)
    den, f = polynomial.clear_denoms(convert=True)
    content, g = f.primitive()
    assert den > 0 and content > 0
    return g


def high(w):
    # W* = W A B, L positive, U=1/L, G=L^2/J.
    v = sp.cancel(w.subs({S: A + B, L: 1 / U, J: 1 / (U**2 * G)}) * U**3 * G)
    return integer_poly(-v, (A, B, U, G))


def low(sign, zd, w, equations):
    # X = A(1+|L|), U = |L|/(1+|L|). Denominator signs of rows
    # 2, 3, 5 are handled separately in verify_cover.
    axes = X, B, U
    d = 1 - U
    sub = {S: X * d + B, A: X * d, L: sign * U / d}
    den = 13125 * (X * d + B) - 22500
    num = 1008 * d + (6000 - 5000 * X * d - 2500 * (X * d + B)) * sign * U
    z = sp.cancel((zd - 1).subs(sub))
    scale = Q(75, 2) ** 2
    pol = [
        4 - X * d - B,
        z,
        den,
        num - X * U**2 * den,
        z**2 * d**2 - scale * B * X**4 * U**6,
    ]
    # Multiply by den^k (1-U)^m and perform polynomial substitution.
    order = [
        (w, 1, 1),
        (equations[0], 3, 2),
        (equations[1], 2, 1),
        (equations[2], 2, 2),
    ]
    for v, k, m in order:
        row = sp.Poly(v, L, J, A, S)
        left = 0
        for (il, ij, ia, is_), coef in row.terms():
            assert m + ia - il - ij >= 0 and k >= ij
            left += (
                coef
                * sign**il
                * U**il
                * X**ia
                * d ** (m + ia - il - ij)
                * (X * d + B) ** is_
                * num**ij
                * den ** (k - ij)
            )
        pol.append(left)
    return [integer_poly(v, axes) for v in pol]


def tensor(poly, box):
    """Bernstein coefficients times a common positive integer."""
    shape = tuple(int(i) + 1 for i in poly.degree_list())
    vals = np.zeros(shape, dtype=object)
    for e, c in poly.terms():
        vals[tuple(int(i) for i in e)] = int(c)
    for i, (left, right) in enumerate(box):
        n = shape[i] - 1
        left, right = Fraction(left), Fraction(right)
        assert left < right
        d = math.lcm(left.denominator, right.denominator)
        a, width = int(left * d), int((right - left) * d)
        matrix = np.empty((n + 1, n + 1), dtype=object)
        for h in range(n + 1):
            for k in range(n + 1):
                matrix[h, k] = sum(
                    math.comb(k, j)
                    * a ** (k - j)
                    * width**j
                    * d ** (n - k)
                    * math.comb(h, j)
                    * (math.factorial(n) // math.comb(n, j))
                    for j in range(min(k, h) + 1)
                )
        vals = np.moveaxis(np.tensordot(matrix, vals, axes=(1, i)), 0, i)
    return vals


def split(ar, axis):
    """de Casteljau on one axis, with common multiplier 2^degree."""
    t = np.moveaxis(ar, axis, 0)
    n = t.shape[0] - 1
    left = np.empty(t.shape, dtype=object)
    right = np.empty(t.shape, dtype=object)
    for k in range(n + 1):
        left[k] = t[0] * (1 << (n - k))
        right[n - k] = t[-1] * (1 << (n - k))
        if k < n:
            t = t[:-1] + t[1:]
    return np.moveaxis(left, 0, axis), np.moveaxis(right, 0, axis)


def verify_cover(sign, branch, polys):
    nodes = 0
    hist = [0] * 9
    depths = [0] * 3
    stack = [(polys.copy(), (0.0, 0.0, 0.0), (132.0, 4.0, 1.0), (0, 0, 0))]
    while stack:
        pol, corner, side, ds = stack.pop()
        nodes += 1
        if nodes > 30000 or max(ds) > 100:
            raise ArithmeticError("Uncovered subbox")
        for j, v in enumerate(pol):
            if v is None:
                continue
            k = branch if j in (2, 3, 5) else 1
            if j < 6:
                if v.max() <= 0 if k == 1 else v.min() >= 0:
                    hist[j] += 1
                    break
                if v.min() > 0 if k == 1 else v.max() < 0:
                    pol[j] = None
            elif v.min() > 0 or v.max() < 0:
                hist[j] += 1
                break
        else:
            # This heuristic only selects the axis. Both halves are proved.
            size = max(1, corner[0] + side[0])
            weights = (side[0] / size, side[1], side[2] * size)
            axis = max(range(3), key=weights.__getitem__)
            ds = tuple(m + (i == axis) for i, m in enumerate(ds))
            side = tuple(t / 2 if i == axis else t for i, t in enumerate(side))
            depths[axis] = max(depths[axis], ds[axis])
            left, right = map(
                list,
                zip(
                    *(split(v, axis) if v is not None else (None, None) for v in pol),
                    strict=True,
                ),
            )
            stack.append(
                (
                    right,
                    tuple(
                        v + side[i] if i == axis else v for i, v in enumerate(corner)
                    ),
                    side,
                    ds,
                )
            )
            stack.append((left, corner, side, ds))
    assert nodes == 2 * sum(hist) - 1
    print(
        "signs",
        sign,
        branch,
        "nodes",
        nodes,
        "leaves",
        sum(hist),
        "depths",
        depths,
        "guards",
        hist,
    )
    return nodes


def matching_pair(zd, w, equations):
    """Exact contraction centered at a rational point, with x_- = 0."""
    a0 = Q("0.029664355871535049216265128680045748")
    l0 = Q("-0.244626928549425870187711925802256027")
    radius = Q(1, 10**26)
    j = (1008 + (6000 - 10000 * A) * L) / (26250 * A - 22500)

    def fix(v):
        return sp.cancel(v.subs(J, j).subs(S, 2 * A))

    def box(v):
        v = sp.Poly(v, A, L, domain=sp.QQ)
        # Bivariate translation in the polynomial ring.
        return sp.Poly(
            v.as_expr().subs({A: a0 + radius * A, L: l0 + radius * L}),
            A,
            L,
            domain=sp.QQ,
        )

    def positive(v):
        num, den = sp.fraction(sp.cancel(v))
        for g in [box(num), box(den)]:
            assert 2 * abs(g.nth(0, 0)) > sum(map(abs, g.coeffs()))
        assert num.subs({A: a0, L: l0}) * den.subs({A: a0, L: l0}) > 0

    f, g, h = [box(sp.fraction(fix(v))[0]) for v in equations]
    jac = sp.Matrix([[a.nth(1, 0), a.nth(0, 1)] for a in (f, g)])
    identity = sp.Matrix([A, L])
    K = identity - jac.inv() * sp.Matrix([f.as_expr(), g.as_expr()])
    for v in K:
        terms = sp.Poly(v, A, L).terms()
        assert sum(abs(c) for index, c in terms) < Q(1, 10**6)
        assert sum(sum(index) * abs(c) for index, c in terms) < Q(1, 10**6)
    assert 2 * abs(h.nth(0, 0)) > sum(map(abs, h.coeffs()))
    z = fix(zd)
    t = j - A * L**2
    W = fix(w) / A**2
    for v in [A, 1 - A, -L, -(26250 * A - 22500), z - 1, t, A * W - 2 * t * z / 5]:
        positive(v)
    print("Opposite signs, actual histories agreeing through 19, degree 20 distinct")


def verify(d, ze, we):
    zd, w, equations = specialize(d, ze, we)
    matching_pair(zd, w, equations)
    high_box = [(Q(169, 100), Q(43, 25)), (0, Q(1, 10000)), (0, Q(1, 50)), (0, Q(3, 5))]
    bounds = tensor(high(w), high_box)
    assert bounds.min() > 0
    print("Large A |L| excluded with", bounds.size, "positive coefficients")
    total = 0
    for sign in (1, -1):
        polys = [
            tensor(f, [(0, 132), (0, 4), (0, 1)]) for f in low(sign, zd, w, equations)
        ]
        for branch in (1, -1):
            total += verify_cover(sign, branch, polys)
    print("All stationary cases excluded through degree 20 in", total, "nodes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O so the checks run.")
    verify(*proof.equations())

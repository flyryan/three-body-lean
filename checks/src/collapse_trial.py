"""Untrusted polynomial proposals for the convex collapse certificate.

Solve the logarithmic shape and symmetric momentum boundary problem by
multiple shooting. Polynomial matching is deliberately approximate. The
separate rational checker is the sole authority on the error or existence
of a velocity. There is no validated time integration in this proposal.
"""

from __future__ import annotations
from fractions import Fraction as F
from decimal import Decimal as D, localcontext
import numpy as np

from .collapse_action import Piece, dynamics, check_gram


def _dec(f):
    return D(f.numerator) / D(f.denominator)


def _expand(y, half, inv, coeff, order):
    """Taylor expansion about each cell center in its own coordinate on [-1,1]."""
    # Internal axes: degree, six variables, cell (including any vectorized trials).
    dy = y.dtype
    decimal = dy == object
    u, v, w, s = map(_dec if decimal else float, inv)
    t = s-1
    c = np.array(list(map(_dec if decimal else float, coeff)), dtype=dy)[:, None]
    a = np.empty((order + 1, 6, y.shape[0]), dtype=dy)
    W = np.empty((order + 1, 4, y.shape[0]), dtype=dy)
    r = np.empty((order + 1, 3, y.shape[0]), dtype=dy)
    z = np.empty_like(r)
    a[0] = y.T
    for n in range(order):
        x, p, b, i, j, k = a[n]
        W[n] = u * i + v * j, u * j + v * k, v * i + w * j, v * j + w * k
        r[n] = x, b + (2*p + s*x)*s, b + (2*p+t*x)*t
        if n:
            factors = (2 * n + np.arange(1, n + 1))[:, None, None]
            z[n] = -np.sum(factors * r[1 : n + 1] * z[n - 1 :: -1], axis=0) / (
                2 * n * r[0]
            )
        else:
            z[n] = c / (r[0] * np.sqrt(r[0]))
        aa, ab, ba, bb = W[: n + 1].transpose(1, 0, 2)
        X, P, B, I, J, K = a[n::-1].transpose(1, 0, 2)

        def conv(A, C):
            return np.sum(A * C, axis=0)

        a[n + 1] = (
            4 * x / 3 - 2 * (conv(aa, X) + conv(ab, P)),
            4 * p / 3 - conv(aa + bb, P) - conv(ab, B) - conv(ba, X),
            4 * b / 3 - 2 * (conv(ba, P) + conv(bb, B)),
            conv(I, aa) + conv(J, ba) - i + z[n, 0] + s*s*z[n, 1] + t*t*z[n, 2],
            conv(I, ab) + conv(J, bb) - j + s*z[n, 1] + t*z[n, 2],
            conv(J, ab) + conv(K, bb) - k + z[n, 1] + z[n, 2],
        )
        a[n + 1] *= half / (n + 1)
    return a.transpose(2, 1, 0)


def _ends(polys):
    odd = polys[:, :, 1::2].sum(axis=2)
    even = polys[:, :, ::2].sum(axis=2)
    return even - odd, even + odd


def _err(polys, first, last):
    left, right = _ends(polys)
    return np.concatenate(
        (left[0, :3] - first, (left[1:] - right[:-1]).reshape(-1), right[-1, 3:] - last)
    )


def _jac(y, half, inv, coeff, order):
    # Complex-step differentiation is only a preconditioner for the proposal.
    n = y.shape[0]
    z = (y[None, :, :] + 1e-25j * np.eye(6)[:, None, :]).reshape(-1, 6)
    pol = _expand(z, np.tile(half, 6), inv, coeff, order)
    dl, dr = [a.imag.reshape(6, n, 6).transpose(1, 2, 0) / 1e-25 for a in _ends(pol)]
    J = np.zeros((6 * n, 6 * n))
    J[:3, :6] = dl[0, :3]
    J[-3:, -6:] = dr[-1, 3:]
    for i in range(n - 1):
        row = slice(3 + 6 * i, 9 + 6 * i)
        J[row, 6 * i : 6 * (i + 1)] = -dr[i]
        J[row, 6 * (i + 1) : 6 * (i + 2)] = dl[i + 1]
    return J


def _admissible(y):
    h, b, k = y[:, :3].T
    return (h > 0).all() and (h * k > b * b).all() and np.isfinite(y).all()


def _basis(H,s):
    x,y,z = H
    return x,y-s*x,z-2*s*y+s*s*x


def _cobasis(B,s):
    p,q,r = B
    return p+2*s*q+s*s*r, q+s*r,r


def _propose(H0, masses, gravity, T, widths, order, digits, guess, shear):
    B, C, c = dynamics(masses, gravity)
    # Horizontal and normal components in the endpoint triangle.
    # An optional shear X -> (X1, X2-s X1) avoids subtracting nearly
    # equal numbers in the Gram determinant at extremely small height.
    H0 = _basis(H0,shear)
    C = (*_basis(C,shear),shear)
    B = _cobasis(B,shear)
    coeff = tuple(T * T * s for s in c)
    first = np.array(H0, float)
    last = 2 * np.array(B, float) / 3
    widths_f = np.array(widths, float)
    half = widths_f / 2
    mid = np.cumsum(widths_f) - half
    base = (4.5 * float(gravity * sum(masses) * T * T)) ** (2 / 3) * np.array(
        _basis((1,F(1,2),1),shear),float
    )
    X = base + (first - base) * np.exp(-0.38 * mid[:, None])
    y = (
        np.column_stack((X, np.tile(last, (len(mid), 1))))
        if guess is None
        else np.array(guess, float)
    )
    # A shorter expansion often suffices for the initial Newton corrections.
    k = min(order, 16)

    def err(Y):
        return _err(_expand(Y, half, C, coeff, k), first, last)

    for iteration in range(45):
        defect = err(y)
        norm = np.max(abs(defect))
        jac = _jac(y, half, C, coeff, k)
        direction = np.linalg.solve(jac, defect).reshape(-1, 6)
        # The momentum scales like the inverse of the height near a
        # collinear endpoint. A small absolute residual can still imply a
        # large correction to that momentum.
        if (
            norm <= 4e-14 * max(1, np.max(abs(y)))
            and np.max(abs(direction) / (1 + abs(y))) < 0.002
        ):
            break
        for j in range(20):
            nxt = y - direction * (0.5**j)
            if _admissible(nxt) and (
                np.max(abs(err(nxt))) < norm
                or np.linalg.norm(np.linalg.solve(jac, err(nxt)))
                < np.linalg.norm(direction)
            ):
                y = nxt
                break
        else:
            raise ArithmeticError(
                "Newton correction stalled. Try narrower cells or continuation."
            )
    else:
        raise ArithmeticError("Proposal did not converge")
    jac = _jac(y, half, C, coeff, k)
    # Only the corrections use binary64. The series and matching defect
    # are evaluated afresh at higher precision on each pass.
    Y = np.array([[D(str(t)) for t in row] for row in y], object)
    ha = np.array([_dec(w) / 2 for w in widths], object)
    H = np.array([_dec(x) for x in H0], object)
    R = np.array([2 * _dec(x) / 3 for x in B], object)
    for iteration in range(4 + digits // 8):
        pol = _expand(Y, ha, C, coeff, order)
        defect = _err(pol, H, R)
        if max(map(abs, defect)) < D(10) ** (-digits):
            break
        if iteration and np.max(abs(y)) > 500:
            jac = _jac(np.array(Y, float), half, C, coeff, k)
        update = np.linalg.solve(jac, np.array(defect, float)).reshape(-1, 6)
        Y -= np.array([[D(str(t)) for t in row] for row in update], object)
    return pol, np.array(Y, float)


def proposal(
    gram,
    masses,
    gravity,
    duration,
    *,
    length=40,
    width=F(1, 2),
    widths=None,
    order=18,
    digits=30,
    guess=None,
    return_guess=False,
    shear=0,
):
    """Return a continuous piecewise polynomial, constant on its infinite tail.

    The first three coordinates are the symmetric edge Gram matrix, in the
    order (xx,xy,yy), and the last three are its symmetric scaled momentum.
    Each local variable increases from -1 to +1 as log time increases.
    """
    masses = tuple(map(F, masses))
    H0 = check_gram(gram)
    gravity, T = F(gravity), F(duration)
    if T <= 0 or min(order, digits) < 2:
        raise ValueError("Check time, degree or precision")
    if widths is None:
        width = F(width)
        if width <= 0 or length <= 0 or F(length) % width:
            raise ValueError("Incompatible width")
        widths = (width,) * int(length / width)
    widths = tuple(map(F, widths))
    if min(widths) <= 0:
        raise ValueError("Nonpositive cell")
    with localcontext() as ctx:
        ctx.prec = digits + 12
        shear=F(shear)
        pol, y = _propose(H0, masses, gravity, T, widths, order, digits, guess, shear)
        den = 1 << (4 * digits)
        rows = [
            tuple(tuple(F(round(z * den), den) for z in col) for col in row)
            for row in pol
        ]
    result = []
    for j, (matrix, dx) in enumerate(zip(rows, widths)):
        if shear:
            columns = [(*_basis(col[:3],-shear), *_cobasis(col[3:],-shear))
                       for col in zip(*matrix)]
            matrix = tuple(zip(*columns))
        patched = []
        for i, col in enumerate(matrix):
            # Exact linear endpoint repair gives C0 matching, including the
            # prescribed Gram matrix at x=0. Derivatives need not match.
            if j or i < 3:
                target = sum(result[-1].coefficients[i]) if j else H0[i]
                difference = target - sum(col[::2]) + sum(col[1::2])
                col = (col[0] + difference / 2, col[1] - difference / 2, *col[2:])
            patched.append(col)
        result.append(Piece(dx, tuple(patched)))
    result.append(Piece(None, tuple((sum(col),) for col in result[-1].coefficients)))
    return (tuple(result), y) if return_guess else tuple(result)

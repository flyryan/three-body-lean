"""Verify the scaled transverse family and the infinite escape estimate."""

import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.near_isosceles import ENERGY, SPEED, Tilt
from src.validated_three_body import Interval as I


def mag(x):
    return max(-x.lower, x.upper)


def scalar_tests():
    # Analytic isosceles reference.
    assert ENERGY == -F(71, 1200)
    assert F(7, 12) < F(".77") ** 2
    assert SPEED**2 - 16 + 8 / F(".77") > 9
    assert SPEED**2 - 16 + 4 / F(".77") - 2 * F(9, 7) ** 2 > 0
    # Escape, inner oscillator and scaled transverse variables.
    C = F(20, 19)
    assert 3 * C * C < 4 and F("1.4") ** 2 - F(8, 20) > F("1.2") ** 2
    assert F("1.415") ** 2 > 2 and F("2.122") ** 2 > F(9, 2)
    assert 2 * C**3 * F("1.415") < 4
    assert C**3 / 2 < F(".59")
    assert F(3, 2) * (F(20, 3) + 6) * C**5 < 25
    assert 6 * F(".59") * F(10, 3) + F(3 * 25, 400) < 13
    assert 4 * F(3, 2) + 2 * F(".59") * F("2.122") + 25 * F("1.415") < 46
    assert F(".62") - F(4, 960) > F(".5")
    assert F("2.1") + F(13, 24) < 4
    assert 1 + F(46, 960) < F("1.5")
    assert F("1.2") - F(50, 960) > 1
    assert F("1.733") ** 2 > 3 and F("1.733") * (F(20, 3) + 6) / 20 < 4
    print("Both analytic sets of tail inequalities passed")


def rational_launch():
    """Verify the exact starting data for the worked example in the guide."""
    n = 10**6
    s = F(2 * n, n**2 + 1)
    c = F(n**2 - 1, n**2 + 1)
    assert 0 < s <= F(1, 1000) and c * c + s * s == 1
    velocity = (SPEED * 2 * s * c, SPEED * (1 - 2 * s * s))
    assert sum(v * v for v in velocity) == SPEED**2
    positions = ((-F(1, 2), 0), (F(1, 2), 0), (0, 0))
    velocities = [tuple(k * v for v in velocity) for k in (-F(1, 3), -F(1, 3), F(2, 3))]
    assert all(sum(v[i] for v in velocities) == 0 for i in (0, 1))
    assert sum(x * v - y * u for (x, y), (u, v) in zip(positions, velocities, strict=True)) == 0
    # Unit masses, G=1, and the three distances 1, 1/2, 1/2.
    assert sum(u * u + v * v for u, v in velocities) / 2 - 5 == ENERGY
    # Use pi > 3.14 and sin(x) >= x - x^3/6 at this small positive angle.
    angle = F("0.00046") * F("3.14") / 180
    assert 4 * s < angle - angle**3 / 6
    print("Rational launch, energy, angular momentum and angular estimate checked")


def inertial():
    s = Tilt(224)

    def pt(x):
        return I.point(x, s.bits)

    def test(x, y):
        z = x - y
        return z.contains(0) and z.width < F(1, 10**42)

    def ds(a, b, u, v):
        return ((a * a + b * b).sqrt(), a * u + b * v)

    for i in range(1, 65):
        zeta = pt(F((-1) ** i, 1000 + i))
        f = zeta.square()
        a = pt(F(2 + i % 7, 11))
        b = pt(F(9 - i % 17, 8))
        X = pt(F(9 + i % 13, 7))
        Y = pt(F(i + 4, 15))
        P = pt(F(-i, 21))
        Q = pt(F(3, 5))
        x = a.square() - f * b.square()
        y = 2 * a * b * zeta
        l = a.square() + f * b.square()
        L = zeta * X
        m, Lm = ds(L - x / 2, Y - y / 2, pt(0), pt(0))
        p, Lp = ds(L + x / 2, Y + y / 2, pt(0), pt(0))
        U = m + p
        k = (m * p).reciprocal()
        h = ENERGY + m.reciprocal() + p.reciprocal() - (Q.square() + f * P.square()) / 3
        d = pt(F(i % 9 - 5, 3))
        c = (1 + h * l - f * d.square()).sqrt()
        state = a, b, c, d, X, Y, P, Q, k, U, U.reciprocal(), pt(0), f
        A, B, C, D, ddX, ddY, dP, dQ, dk, dU, dz, dt, df = s.rhs(state)
        assert test(dt, l) and test(df, pt(0)) and test(A, c) and test(B, d)
        assert test(ddX, l * P) and test(ddY, l * Q)
        dx = 2 * (a * c - f * b * d)
        dy = 2 * zeta * (a * d + b * c)
        dl = 2 * (a * c + f * b * d)
        u = (
            2 * (c * c - f * d * d + a * C - f * b * D) - dx * dl * l.reciprocal()
        ) * l.square().reciprocal()
        v = (
            2 * zeta * (2 * c * d + a * D + b * C) - dy * dl * l.reciprocal()
        ) * l.square().reciprocal()
        m, Lm = ds(L - x / 2, Y - y / 2, zeta * ddX - dx / 2, ddY - dy / 2)
        p, Lp = ds(L + x / 2, Y + y / 2, zeta * ddX + dx / 2, ddY + dy / 2)
        rm = m.reciprocal()
        rp = p.reciprocal()
        assert test(dU, Lm * rm + Lp * rp) and test(dz, -dU * U.square().reciprocal())
        assert test(dk, -k * (Lm * rm.square() + Lp * rp.square()))
        for t, y0, Y0, V in ((u, x, L, zeta * dP), (v, y, Y, dQ)):
            a1 = (Y0 + y0 / 2) * rp * rp * rp
            a2 = (Y0 - y0 / 2) * rm * rm * rm
            base = -2 * y0 * (l * l * l).reciprocal()
            assert test(t, base + a2 - a1)
            assert test(V * l.reciprocal(), -F(3, 2) * (a2 + a1))
            assert not test(t, base + a1 - a2)
    print("64 physical acceleration tests, including 128 sign controls")


def certify(refine):
    s = Tilt(224 if refine else 196)
    fmax = F(1, 10**6)
    h = F(1, 2)
    n = 0
    p = None
    best = F(0)
    # Restart from the full box at each cut, never from its midpoint alone.
    for x, y, N in [(0, h, 64), (h, 2, 32), (2, 6, 24), (6, 12, 16), (12, 16, 16)]:
        if refine:
            N += 8
        p, boxes = s.run(
            x, y, 0, fmax, F(1, N), 38 if refine else 34, 15 if refine else 12, 2, p
        )
        n += len(boxes)
        for cell in boxes:
            a, b, c, d, X, Y, P, Q, k, U, z, t, f = cell
            l, _x1, _y1, S, T, e, _m, _d = s.fields(cell)
            radius = l.square() / 2 + F(2, 3) * (Y.square() + f * X.square())
            assert radius.lower > F(1, 4)
            assert S.lower - mag(T) / 1000 > F(1, 5)
            assert min(k.lower, U.lower, z.lower) > 0
            assert e.upper < 0
            assert l.lower > F(1, 10) or (a * d - b * c).lower > 1
            value = mag(
                2 * I.point(3, s.bits).sqrt().reciprocal() * T * radius.reciprocal()
            )
            best = max(value, best)
        if y == h:
            assert s.fields(p)[4].lower > 1
    # Compare the full interval bounds to the rounded limits in the draft.
    assert n == (464 if refine else 336)
    assert best < F("3.085" if refine else "3.133")
    a, b, c, d, X, Y, P, Q, k, U, z, t, f = p
    l, _ax, _ay, S, T, e, _M, _D = s.fields(p)
    r = (Y * Y + f * X * X).sqrt()
    dr = (Y * Q + f * X * P) * r.reciprocal()
    assert r.lower > F("20.63") and dr.lower > F("1.407")
    assert e.upper < -F(".62") and (-e * b * b + d * d).upper < 1
    assert (a * d - b * c).lower > F("1.211")
    assert mag(P) < F("2.1") and mag(X) < 2 * r.lower
    assert t.lower > 12 and t.upper < 13
    print(
        s.bits,
        n,
        "cells, shape bound",
        float(best),
        "tail radius and speed above",
        float(r.lower),
        float(dr.lower),
        "scaled spin above",
        float((a * d - b * c).lower),
    )
    return p


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled. Remove -O and -OO.")
    scalar_tests()
    rational_launch()
    inertial()
    first = certify(False)
    second = certify(True)
    for x, y in zip(first, second, strict=True):
        assert max(x.lower, y.lower) <= min(x.upper, y.upper)
    print("ISOSCELES ESCAPE CHECKS PASSED")

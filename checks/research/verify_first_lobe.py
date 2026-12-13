"""Two independently meshed covers, three very close pole shots per mesh.

The sign of a sample never stands for the sign of an entire band. The bounds
on the partial derivatives and the comparison in first_lobe.md are essential.
"""

import argparse
import sys
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from research import verify_sector
from src import energy_lobe as l
from src import pole_series as p
from src.validated_three_body import UnverifiedStep


def audit():
    # Differentiate before substituting the variables v,w as independent
    # positive root coordinates. F_B and G_B are total partials in D and k.
    v, w, k, a, c = sp.symbols("v w k a c", positive=True)

    def D(x):
        return sp.diff(x, v) / v - sp.diff(x, w) / w

    def K(x):
        return sp.diff(x, v) / v + sp.diff(x, k)

    f = v * w / 2
    g = k * v / w

    def check(x):
        assert sp.cancel(x) == 0

    check(
        K(f)
        + (D(f) - K(g)) * c * w**2
        - D(g) * c**2 * w**4
        + c * v * w
        - (w * (1 - c * (v**2 - w**2 + 2 * k)) / (2 * v) - D(g) * c**2 * w**4)
    )
    h = K(f) + (D(f) - K(g)) * a - D(g) * a**2

    def quadratic(x):
        return K(K(x)) + 2 * a * D(K(x)) + a * a * D(D(x))

    check(K(h) + a * D(h) - quadratic(f) + a * quadratic(g))
    check(sp.diff(h, a) - K(g) - D(g) * a - (D(f) - 2 * K(g) - 3 * D(g) * a))
    check(K(K(f)) + w / (2 * v**3))
    check(D(K(f)) + 1 / (2 * v * w) + w / (2 * v**3))
    check(D(D(f)) + w / (2 * v**3) + 1 / (v * w) + v / (2 * w**3))
    check(K(K(g)) - 2 / (v * w) + k / (v**3 * w))
    check(D(K(g)) - 1 / (v * w) - v / w**3 - k * (-1 / (v**3 * w) + 1 / (v * w**3)))
    check(D(D(g)) - k * (-1 / (v**3 * w) + 2 / (v * w**3) + 3 * v / w**5))
    # Numerical constants in the majorant of |S|/w and two slope barriers.
    r, u, W, C, M = map(F, ("2.44", "2.70", "1.04", ".21", ".10"))
    assert r * r < 6 and (u * u / 2 - M) ** 2 > F(25, 2)
    assert (3 + W * W / 2) ** 2 > F(25, 2) and (6 - W * W) * C > 1
    B = (1 + C * W**2) ** 2 / (2 * r**3) + C / r + C**2 * (W**2 / r + u / 2)
    B += C * (
        2 / r + 2 * C * (W**2 / r + u + M / r) + C**2 * M * (2 * W**2 / r + 3 * u)
    )
    assert B < F(".68") < (3 * r / 2 - W**2 / (2 * r)) / 5
    assert F(".03") * r / (l.L_MAX * F("6.5")) > F(".75")
    # Symbolic equations for the measured-energy second derivatives.
    dt, dl, dtt, dtl, dll, kt, kl, ktt, ktl, kll = sp.symbols(
        "dt dl dtt dtl dll kt kl ktt ktl kll"
    )
    tau, L = sp.symbols("tau L")

    def poly(a, b, c, d, e):
        return a * tau + b * L + (c * tau**2 + 2 * d * tau * L + e * L**2) / 2

    S = poly(dt, dl, dtt, dtl, dll)
    X = poly(kt, kl, ktt, ktl, kll)

    def Y(f):
        return sp.diff(f, tau) - sp.diff(X, tau) * sp.diff(f, L) / sp.diff(X, L)

    def Z(f):
        return sp.diff(f, L) / sp.diff(X, L)

    r = -kt / kl
    x = dl / kl

    def at(t):
        return t.subs({L: 0, tau: 0})

    check(at(Y(S)) - dt - r * dl)
    check(at(Z(S)) - x)
    check(
        at(Y(Y(S)))
        - dtt
        - 2 * r * dtl
        - r * r * dll
        + x * (ktt + 2 * r * ktl + r * r * kll)
    )
    check(at(Z(Y(S))) - (dtl + r * dll - x * (ktl + r * kll)) / kl)
    check(at(Z(Z(S))) - (dll - x * kll) / kl**2)
    print("Rational barriers and characteristic derivatives checked.")


def check_readings(rows):
    """Check the outward-rounded inputs to ThreeBody.Lobe.Shots."""
    (xa, sa), (xb, sb), (xc, sc) = rows
    y, _ = l.target(l.H_EXAMPLE, sb.bits)
    for step in (xa - xb, xb - xc):
        assert step.lower > 0 and step.upper < F(164, 10**39)
    for outside in (sa, sc):
        assert (sb - outside).lower > F(129, 10**77)
    assert -F(1, 10**82) < (sb - y).lower <= (sb - y).upper < F(1, 10**82)
    print("Three height and log-radius readings satisfy the Lean input bounds.")


def main(refine=False):
    audit()
    verify_sector.audit()
    chart = p.chart(p.system((1, 1, 1), bits=480), 26)
    coarse = None
    heights = (
        ("0.13299", "0.05466", "0.05537"),
        ("0.133", "0.05114", "0.05176"),
        ("0.13314", "0.0020214", "0.0020224"),
        ("0.13314578", "9.8120419e-8", "9.8120422e-8"),
        ("0.13314578028061", "8.7213321e-14", "8.7213322e-14"),
    )
    for mesh in range(2 if refine else 1):
        theorem = l.certify(mesh)
        print("Mesh", mesh, "cells", theorem.cells)
        l.bound(theorem.height, F(".1331457802806102"), F(".1331457802806103"))
        l.bound(theorem.slope, F(".00445693700789"), F(".00445693700790"))
        for row in heights:
            h, a, b = map(F, row)
            z = theorem.critical(h)
            l.bound(z, a, b)
            print(row[0], float(z.lower), float(z.upper))
        for h in [F(".13298"), F(".13315")]:
            try:
                theorem.critical(h)
            except ValueError:
                pass
            else:
                raise AssertionError("Bound outside scope")
        z, rows, width = l.close_up(theorem, chart)
        check_readings(rows)
        a = F(".0512639498341824438596278394579157832049153145758459961296636899537415")
        l.bound(z, a, a + F(1, 10**70))
        assert z.width < F(3, 10**71) and width < F(5, 10**37)
        if coarse is not None:
            assert max(coarse.lower, z.lower) <= min(coarse.upper, z.upper)
        coarse = z
        print("Three amplitudes separated by 1e-36, spread in t <", float(width))
        print(
            "Energy bracket in units of 1e-72",
            z.lower * 10**72 // 1,
            -(-z.upper * 10**72 // 1),
        )
        if mesh == 0:
            try:
                l.close_up(theorem, chart, amplitude=l.A_EXAMPLE + F(1, 10**28))
            except UnverifiedStep as e:
                assert "bracket" in str(e)
            else:
                raise AssertionError("Three samples on the same side")
            print("Deliberately shifted samples rejected")
    print("Theorem CF inequalities verified on the stated energy and height domain.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled. Remove -O and -OO.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--refine", action="store_true")
    main(parser.parse_args().refine)

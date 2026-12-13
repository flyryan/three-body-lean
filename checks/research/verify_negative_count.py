"""Analytic identity checks, universal constants and two-branch certificates."""

import sys
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import two_direct as tw
from src.direct_collapse import dilation
from src.real_bounds import pi
from src.validated_three_body import UnverifiedStep

MASSES = (3, 4, 5)
POSITIONS = ((1, 3, 0), (-2, -1, 0), (1, -1, 0))


def identities():
    # (NC3) without inequalities
    t = sp.symbols("t", positive=True)
    I = sp.Function("I")(t)
    r = sp.Function("r")(t)
    k, h, V = sp.symbols("k h V", positive=True)
    lhs = sp.diff(r**2 * sp.diff((I - r**2) / r, t), t)
    rhs = r * (2 * (V - k / r) + k * (I - r**2) / r**3)
    assert (
        sp.simplify(
            sp.expand(lhs).subs(
                {
                    sp.diff(I, t, 2): -4 * h + 2 * V,
                    sp.diff(r, t, 2): -k / r**2,
                    sp.diff(r, t) ** 2: 2 * k / r - 2 * h,
                }
            )
            - rhs
        )
        == 0
    )
    # (NC5)
    w = sp.Function("w")(t)
    assert (
        sp.simplify(
            6 * sp.sqrt(t) * sp.diff(sp.sqrt(t) * (4 * t * w.diff(t) - w) / 3, t)
            - (10 * t * w.diff(t) - w + 8 * t * t * w.diff(t, 2))
        )
        == 0
    )
    # Scaling field in (NC6) for any individual component. In a degree -1
    # potential, Hess(U)X=-2 X'', Hess(U)X'=X'''.
    z = I / 2 + sp.Rational(3, 4) * (1 - t) * I.diff(t)
    assert (
        sp.simplify(
            z.diff(t, 2) + I.diff(t, 2) - sp.Rational(3, 4) * (1 - t) * I.diff(t, 3)
        )
        == 0
    )
    assert sp.simplify(z.diff(t).subs(t, 1) + I.diff(t).subs(t, 1) / 4) == 0
    # Primitive behind (NC8).
    J = sp.Function("J")(t)
    f = (
        sp.Rational(3, 4)
        * t ** (-sp.Rational(1, 3))
        * (J - sp.Rational(3, 4) * t * J.diff(t))
    )
    quad = (
        J / 4
        - sp.Rational(3, 8) * t * J.diff(t)
        + sp.Rational(9, 16) * t * t * (J.diff(t, 2) + 2 * h)
    )
    assert (
        sp.simplify(
            t ** (-sp.Rational(4, 3)) * quad
            + f.diff(t)
            - sp.Rational(9, 8) * h * t ** sp.Rational(2, 3)
        )
        == 0
    )
    # (NC8) after inserting the physical virial equation.
    s, D, j = sp.symbols("s D j")
    Q = j - 2 * D * s - 2 * h * s * s + 2 * (s - t) * V
    assert (
        sp.expand(
            Q
            - sp.Rational(3, 4) * s * Q.diff(s)
            - (j - s * D / 2 + h * s * s + 2 * (s / 4 - t) * V)
        )
        == 0
    )
    print(
        "Radial comparison, energy slope, Jacobi field, virial primitive passed.",
        flush=True,
    )


def constants():
    t, x = tw.threshold(128)
    assert F("2.2788626600758283") < t.lower < t.upper < F("2.2788626600758286")
    assert F("0.8251830670950390") < x.lower < x.upper < F("0.8251830670950393")
    assert t.upper < 3 * pi(144).lower / 4
    assert tw._sincos(F(2), 1, 16)[0] > F(2, 3) and tw._sincos(F(5, 2), 1, 16)[1] < F(
        5, 6
    )
    s = F(1, 64)
    assert F(9, 4) * s + 3 * s * s + F(27, 40) < F("0.72")
    assert F(3, 2) * s * F(1, 4) < F("0.006")
    assert F(3, 4) ** 2 > (3 * F("0.27")) ** 3
    assert (2 / (3 * pi(144).lower ** 2)) ** 3 < F("0.1") ** 3 * F(3, 4) ** 4
    assert F("0.306") / F("0.27") + F("0.72") < F(243, 128)
    assert F(8) * F(243, 128) == F(3) * 9 * F(3, 4) ** 2
    print("Outward cutoff", float(x.upper), "and strict constants passed.", flush=True)


def examples():
    q = ((0, 0, 0), (1, 0, 0), (F(3, 5), F(7, 10), 0))
    m = (17, 26, 41)
    # Upper limits are certified for all smaller H, using the endpoint
    # potential bound (no information about velocities).
    for x, M, G in ((POSITIONS, MASSES, 1), (q, m, F(1, 378))):
        d = tw.region(tw.spatial_gram(x), M, G, -1)
        h = F("0.826") / d.ratio.lower
        greater = tw.region(d.gram, M, G, -h)
        assert greater.ratio.lower > greater.cutoff.upper and greater.count is None
        cost = tw.early_test(greater)
        assert cost.direct_only and cost.required - cost.available > F("0.03")
        print(
            "All short motions direct through ratio 0.826",
            float(cost.required),
            float(cost.available),
            flush=True,
        )
    for x, M, G, e, a, b in (
        (POSITIONS, MASSES, 1, -8, "1.38718679467", "7.77012504698"),
        (q, m, F(1, 378), F(-35, 8), "1.10596763579", "6.15243830555"),
        (q, m, F(1, 378), -5, "1.18673527330", "4.75461054267"),
        (q, m, F(1, 378), F(-7, 2), "1.02267905983", "9.12022290735"),
        (POSITIONS, MASSES, 1, F("-9.90"), "1.57418907982", "5.08280738879"),
    ):
        pair = tw.both(x, M, G, e)
        assert pair.data.count == 2 and tw.early_test(pair.data).direct_only
        assert dilation(pair.short.launch).lo > 0 > dilation(pair.long.launch).hi
        assert pair.exclude(x, ((0, 0, 0),) * 3)
        for c, t, window in zip(
            pair.launches, (F(a), F(b)), pair.data.windows, strict=True
        ):
            assert c.energy().contains(e) and 0 < c.start < c.stop
            assert c.stop - c.start <= F(2, 10**11)
            assert t - F(2, 10**11) < c.start < c.stop < t + F(2, 10**11)
            assert window[0] < c.start < c.stop < window[1]
        for modified in (pair.short, replace(pair.long, target=e - 1)):
            try:
                tw.assemble(pair.data, pair.short, modified)
            except (ValueError, UnverifiedStep):
                pass
            else:
                raise AssertionError("Incompatible pair accepted")
        print(
            M,
            "energy",
            e,
            "ratio",
            float(pair.data.ratio.upper),
            "short and long",
            a,
            b,
            "clock widths <=2e-11",
            flush=True,
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This verification requires assertions")
    identities()
    constants()
    examples()

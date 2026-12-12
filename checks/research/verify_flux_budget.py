"""Independent constants and stress tests for the advance probability bounds."""

import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

from flint import arb as R
from flint import ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.flux_budget import ensemble

TARGET = F(1, 2**53)
M = (3, 4, 5)
TABLE = {
    "zero": (3, 54, 358, 93, 86),
    "plane": (4, 36, 333, 63, 60),
    "space": (6, 22, 313, 38, 39),
}


def ball(x):
    x = F(x)
    return R(x.numerator) / x.denominator


def constants():
    # Binomial expansion of sqrt(1-x) after its constant has negative terms.
    integral = 4 - F(2, 5) - F(1, 18) - F(1, 52)
    assert 8 * integral < 9 * F(314, 100)
    assert F(63, 25) ** 3 > 16 and F(241, 100) ** 5 > 81
    assert F(16, 81) < F(314, 900)
    for k in (3, 4, 6):
        assert 2**k * F(2, 5) ** (k - 2) >= 1
    assert (F(314, 400) + F(1, 2)) ** 2 > F(1, 2)


def reference(masses, k, e, radius):
    # Physical coefficients and sphere areas computed before cancellation.
    pi = R.pi()
    area = {2: 4 * pi, 3: 2 * pi * pi, 5: pi**3}
    unit_ball = {2: pi, 3: 4 * pi / 3, 5: 8 * pi * pi / 15}
    d = 2 if k != 6 else 3
    r = ball(radius)
    W = sum(x * y for i, x in enumerate(masses) for y in masses[:i])
    kap = ball(F(W) ** 3 / sum(masses)).sqrt()
    C = R(0)
    for i, x in enumerate(masses):
        for y in masses[:i]:
            C += ball(x * y) / kap / (1 / ball(x) + 1 / ball(y)).sqrt()
    v = C * {3: R(2), 4: R(63) / 25, 6: R(241) / 100}[k]
    q = R(k - 2) / 2
    p = R(k - 1) / 2
    f = 3 / (2 * area[2 * d - 1] * area[k - 1] * (2 + 2 * ball(e)) ** q)
    u = 2 * (v + ball(max(e, 0)) * r)
    flux = f * area[2 * d - 1] * unit_ball[k - 1] * (r * u) ** p
    volume = (
        f * area[2 * d - 1] * area[k - 1] * u**q * r ** (p + R(3) / 2) / (p + R(3) / 2)
    )
    return flux, volume


def table():
    for model, (k, b0, t0, b1, t1) in TABLE.items():
        pos = ensemble(M, 0, model)
        neg = ensemble(M, F(-1, 4), model)
        for rule, h, b in [(pos, None, b0), (neg, 2**40, b1)]:
            assert rule.clearance_bits(TARGET, h) == b
            assert rule.risk(F(1, 1 << b), h) < TARGET < rule.risk(F(2, 1 << b), h)
            r = F(1, 1 << b)
            flux, _ = reference(M, k, rule.energy, r)
            t = ball(h) if h else (2 + 2 * ball(r)) * (4 - 2 * ball(r)).sqrt() / 3
            assert flux * t < ball(TARGET)
        p = R(k - 1) / 2
        x = 4 + R(4).log() * 2 + 2 * (R(298) * 2 / 3 + b0) * R(2).log()
        y = pos.positive_clock(TARGET, 2**300)
        assert t0 - 1 < y < t0 and x < ball(y)
        flux, volume = reference(M, k, F(-1, 4), 1)
        t = (
            4
            + R(4).log() * 2
            + 2 * (1 + ((4 * flux + volume) / ball(TARGET)).log()) / p
        )
        delta, z = neg.block_clock(TARGET)
        assert delta == 4 and t1 - 1 < z < t1 and t < ball(z)
        print(
            model,
            "all-future bits",
            b0,
            "clock at 2^300",
            float(y),
            "bits through 2^40",
            b1,
            "per block",
            float(z),
        )


def robustness():
    n = 0
    for m in [M, (1, 1, 1), (10**20, F(1, 2**28), F(3, 8))]:
        for e in [F(-3, 8), F(-1, 29), 0, F(6, 7), 2**12]:
            for model, (k, *_) in TABLE.items():
                rule = ensemble(m, e, model)
                for r in (F(1, 2**400), F(3, 7), 1, 27):
                    flux, vol = reference(m, k, e, r)
                    for x, y in ((rule.flux(r), flux), (rule.volume(r), vol)):
                        assert ball(x) > y and ball(x) - y < y / 2**80
                        n += 1
    # Finite invariant spaces, deterministic returns, including correlated spikes.
    for g in product((0, 1, 5), repeat=6):
        for lam in (F(1, 2), 2, 4):
            bad = sum(
                any(sum((g + g)[a : a + i]) > lam * i for i in range(1, 7))
                for a in range(6)
            )
            assert lam * bad <= sum(g)
    print(n, "directed factor checks and 2187 maximal inequalities passed")


def rejection():
    f = ensemble(M, F(-1, 4))
    for fn in [
        lambda: ensemble(M, F(-2, 5)),
        lambda: ensemble((0, 1, 2), 0),
        lambda: ensemble(M, 0, "unknown"),
        lambda: f.risk(F(1, 2)),
        lambda: f.risk(2, 3),
        lambda: f.positive_clock(TARGET, 2),
        lambda: f.block_clock(TARGET, F(101, 100)),
        lambda: f.clearance_bits(0, 1),
        lambda: f.block_clock(1),
    ]:
        try:
            fn()
        except ValueError:
            continue
        raise AssertionError("Invalid hypothesis accepted")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    with ctx.workprec(352):
        constants()
        table()
        robustness()
        rejection()
    print("Advance risk checks passed")

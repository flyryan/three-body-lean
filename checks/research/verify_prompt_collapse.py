"""Independent arithmetic for the prompt negative-energy exclusion theorem."""

import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from research.verify_direct_fold import G, M, Q, reject
from src import prompt_collapse as pc
from src.direct_fold import domain


def algebra():
    # Kepler travel comparison and the trial action.
    r, u = sp.symbols("r u", positive=True)
    v = sp.sqrt((1 - r) / r)
    t = (sp.asin(sp.sqrt(r)) - sp.sqrt(r * (1 - r))) / sp.sqrt(2)
    assert sp.simplify(sp.diff(t, r) - 1 / (sp.sqrt(2) * v)) == 0
    path = (2 - u) * u ** sp.Rational(2, 3)
    assert sp.integrate(sp.diff(path, u) ** 2 / 2, (u, 0, 1)) == sp.Rational(67, 42)
    assert (
        sp.factor((1 + u) / 2 - 1 / (2 - u)) == u * (u - 1) / (2 * (u - 2))
        or sp.simplify((1 + u) / 2 - 1 / (2 - u) - u * (1 - u) / (2 * (2 - u))) == 0
    )
    # T >= 2P/3 would contradict the value at the radial trial.
    assert 3 - 6 * F("1.012") * F(".110") / F("3.14") > (
        F(67, 42) * F(9, 2) * F("1.012") ** 2 / F("3.14") ** 2 + F(15, 8) * F("1.012")
    )
    assert F(".110") ** 2 > F(".012")
    # Normalized inverse square root remainder at squared length 1 + x.
    assert (
        sp.simplify(
            1 / r
            - 1
            + (r * r - 1) / 2
            - (r * r - 1) ** 2 * (r + 2) / (2 * r * (1 + r) ** 2)
        )
        == 0
    )
    # Scalar inequalities for all inward monotone collapses.
    a = F(1, 4)
    assert F(".685") ** 2 <= 1 - 2 * a * F("1.06")
    zz = F(".685")
    c = 2 * F(".534") * (2 + zz) / (zz * (1 + zz) ** 2)
    assert c < F("1.5")
    assert (1 - a * a / 2 - F("1.5") * a * a) ** 2 * F("2.1") ** 2 > 3
    # exp(2.1/4)<1.70 by summing the first six terms and a geometric tail.
    z = F("2.1") / 4
    s = b = F(1)
    for i in range(1, 6):
        b *= z / i
        s += b
    assert s + b * z / 6 / (1 - z / 7) < F("1.70")
    assert F(".117") * F("1.70") < a and F("1.012") - a * a / 2 < F(".981")
    assert F("1.006") ** 2 > F("1.012")
    assert F(".006") ** 2 < a * a * F(".019") * (F("1.12") - F("1.012"))
    print(
        "Radius, action, variation, shell and short-branch inequalities passed.",
        flush=True,
    )


def independent():
    # Different grid, rounding base, one-step enclosure and time bound.
    # All arithmetic is exact. Only propagated bounds are rounded.
    N = 10**12

    def down(x):
        return F((x * N) // 1, N)

    def up(x):
        return -down(-x)

    def root(x):
        return F(isqrt((x * N * N) // 1), N)

    def sky(s):
        p = root(1 - 2 * F("1.06") * s)
        return 1 + 2 * F(".534") * s * s * (p + 2) / (p * (1 + p) ** 2)

    assert (F(78, 500)) ** 2 > 2 * F(".012")
    h = F(1, 2400)
    s_max = x_max = d_max = F(0)
    count = 0
    for i in range(-78, 78):
        s = F(".117")
        a, b = F(i, 500), F(i + 1, 500)
        low = 1 + min(a * a, b * b) / 2
        high = F("1.012")
        t = F(0)
        for j in range(2300):
            dz = b - a
            for mul in (F(1, 4), F(2, 5), F(2, 3), F(1), F(2), F(4), F(8)):
                safe = low - mul * dz / 2
                xmin = safe - max(a * a, b * b) / 2
                W = max(F(0), sky(s + mul * dz) - safe)
                rate = xmin - W
                assert rate > 0
                angular = (root(2 * W) + F(1, N)) / rate
                loss = max(F(0), b) * W / rate
                if max(angular, 2 * loss) < mul:
                    break
            else:
                raise RuntimeError(f"No barrier at {i=} {j=} {float(s)=}")
            if j:
                t = down(t + dz * root(xmin))
            low = down(low - dz * loss)
            high = up(high + dz * max(F(0), -a) * W / rate)
            s = up(s + dz * angular)
            x = high - b * b / 2
            count += 1
            # arcsin(y)>=y+y^3/6+3y^5/40
            if (
                b > 0
                and 0 < x < 1
                and t * root(F(2))
                > F(355, 226)
                - root(1 - x) * (1 + root(x) + (1 - x) / 6 + 3 * (1 - x) ** 2 / 40)
            ):
                d_max = max(d_max, high)
                x_max = max(x_max, x)
                s_max = max(s_max, s)
                break
            a, b = b, b + h
        else:
            raise RuntimeError("No crossing")
    print(
        "Independent decimal comparison",
        count,
        *(float(v) for v in (s_max, d_max, x_max)),
        flush=True,
    )
    assert count == 218052
    assert s_max < F(".405") and d_max < F("1.013") and x_max < F(".888")


def guards():
    a = pc.guard(Q, M, G, standard=True)
    b = pc.guard(Q, M, G, standard=True, start_bits=9, step_bits=11)
    assert (a.strips, a.cells) == (80, 47769) and (b.strips, b.cells) == (160, 190975)
    assert a.margin > F(".000009") and b.margin > F(".000002")
    for z in (a, b):
        assert (
            z.chord_max < F(".405")
            and z.d_max < F("1.013")
            and z.radial_max < F(".888")
        )
        assert all(z.covers(F(e)) for e in ("-9.579469011004", "-9.575", "-9.60"))
        assert not z.covers(F("-9.55"))
    assert F(".997") * (1 - 2 * F(".405") ** 2) - 2 * F(".405") * F(".078") > F(1, 2)
    assert F(".078") ** 2 > 1 - F(".997") ** 2
    assert F("1.0065") ** 2 > F("1.013")
    assert F(".0065") ** 2 < F(1, 16) * F(".112") * F(".107")
    assert domain(Q, M, G).covered and pc.geometry(Q, M, G).inertia == F(4249, 540)
    assert pc.shell(M, G, F(1, 4)).potential_floor / pc.shell(
        M, G, F(1, 4)
    ).kappa.upper > F("1.1238")
    assert (
        F("9.5660119067") ** 2
        < a.geometry.kappa2 / a.geometry.inertia
        < F("9.5660119068") ** 2
    )
    assert (
        F("9.6795856406") ** 2
        < a.geometry.kappa2 * a.geometry.potential.lower**2 / a.geometry.inertia
    )
    assert (
        F("9.6795856407") ** 2
        > a.geometry.kappa2 * a.geometry.potential.upper**2 / a.geometry.inertia
    )
    reject(lambda: pc.guard(((0, 0, 0), (1, 0, 0), (0, 1, 0)), M, G, standard=True))
    reject(lambda: pc.guard(Q, M, G, deadline=2))
    reject(lambda: pc.guard(Q, M, G, F(11, 10)))
    print(
        "Both dyadic mesh proofs, standard domain and failure controls passed.",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    algebra()
    guards()
    independent()

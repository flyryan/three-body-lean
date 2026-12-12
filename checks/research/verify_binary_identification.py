"""Check the mass and direction tests at an isolated binary."""

import sys
from pathlib import Path

import sympy as s
from sympy import Rational as Q

DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(DIR.parent))
sys.path.insert(0, str(DIR))

import verify_collision_trace_coefficients as ks

from src import binary_observation as bo


def check_polynomials():
    r, c, H, x, p, y, V, z = bo.PARAMS
    R, u = bo.R, bo.u
    j = bo.jet_polynomials()
    assert j[:5] == (1, 0, 0, 2 * p, 1)
    assert j[5] == j[7] == j[11] == 0
    assert s.expand(j[6] - (V - 2 * H / 9 - 2 * z / 5)) == 0
    assert 175 * j[8] == z * z and 27 * j[9] == -2 * H * p
    P, V0, C, D, K = bo._multipoles(j, z)
    assert P == p and s.expand(V0 - V + 2 * H / 9) == 0
    assert s.expand(C - H * r * (3 * x * x - 1)) == 0
    assert s.expand(D - H * r * c * x * (5 * x * x - 3)) == 0
    assert s.expand(K - H * r * (c * c + r) * (35 * x**4 - 30 * x * x + 3)) == 0
    A, B = bo.projections(j, z, False)
    for v in A, B:
        assert s.expand(v.subs({R: H * r, u**2: c**2 + 4 * r})) == 0
    assert s.expand(91 * j[13] + 4 * H * r * (5 * p * x**2 - p - 2 * x * y)) == 0
    assert j[15].subs(x, 0).coeff(y) == -2 * c * H * r / 63
    assert j[16].coeff(y, 2) == 73 * H * r / 2600
    for k in (15, 16):
        diff = s.rem(j[k].subs({x: -x, y: -y}) - j[k], x * x - Q(3, 5), x)
        expected = (
            8 * H * c * r * (p * x - y) / 63
            if k == 15
            else 63 * H * c * r * x * (c * c + 2 * r) / 3250
        )
        assert s.expand(diff - expected) == 0
    top = s.expand(j[16].subs({x: 1 / s.sqrt(3), r: 1, V: 2 * H / 9})).coeff(H, 2)
    assert top == -Q(547, 1719900)
    print(
        "All binary scalar rows through 16, both critical angles and large-H limit passed"
    )


def physical_ks():
    # Revert the independent KS clock to *degree 22* and normalize.
    degree = 22
    s0 = ks.z
    first = (1, 1, 1, 0)
    state = ks.ks_taylor(first, degree + 2)
    ks.check_ks_constraints(state, degree + 2)
    u, _, y, _, _, _, t = state
    clock = s0
    for k in range(2, degree + 1):
        clock -= ks.coefficient(ks.compose(t, clock, k + 2), k + 2) * s0**k / 3
    assert ks.compose(t, clock, degree + 2) == s0**3
    raw = ks.compose(ks.MU * ks.dot(u, u) ** 2 + ks.NU * ks.dot(y, y), clock, degree)
    raw = [s.Rational(ks.coefficient(raw, k)) for k in range(degree + 1)]
    assert raw[0] == Q(300, 7) and raw[4] == 6
    tau = (raw[0] / raw[4]) ** Q(3, 4)
    scaled = [raw[k] * tau ** Q(k, 3) / raw[0] for k in range(degree + 1)]
    # KS uses the lighter body first; reverse the inner vector.
    ratio = s.sqrt(Q(18, 7))
    h = ratio**3 / (1 - Q(4, 7))
    speed = tau**2 / 5
    seed = bo.Seed(
        Q(4, 7),
        ratio / 3,
        h,
        -Q(2, 3),
        3 * tau / 25,
        -2 * tau / 5,
        speed,
        9 * (speed / 2 - 2 * h / 9 - Q(1, 5) * tau**2 / raw[0]) / 2,
    )
    obs = bo.observe(seed, degree)
    for i, (a, b) in enumerate(zip(obs, scaled, strict=True)):
        assert s.simplify(a - b) == 0, (i, a, b)
    inverse = bo.recover(scaled, ratios=(Q(4, 7), ratio))
    assert len(inverse) == 1
    assert all(
        s.simplify(x - y) == 0
        for x, y in zip(inverse[0].entries(), seed.entries(), strict=True)
    )
    assert inverse[0].masses(2, 6) == (2, 1, 4)
    print(
        "Exact KS reversion through degree 22 and inverse, including the pair swap, passed"
    )


def unknown():
    seed = bo.Seed(Q(1, 4), Q(3, 4), Q(125, 48), Q(1, 3), Q(1, 7), -Q(1, 3), 2, 1)
    j = bo.observe(seed)
    for f in (1, -1):
        a, b = bo.projections(j, s.Integer(f), False)
        h = seed.H
        u = bo.u
        f1, f2 = [s.Poly(v.subs({bo.H: h, bo.R: h - u**3}), u) for v in (a, b)]
        assert (f1.degree(), f2.degree()) == (12, 9)
        assert f1.gcd(f2).monic().as_expr() == (u - Q(5, 4) if f == 1 else 1)
    assert bo.recover(j[:15]) == (seed,)
    masses = seed.masses(2, (Q(81, 4) * 4 * 36**3 / 15) ** Q(1, 3))
    assert masses == (12, 3, 5)
    print("Degree 14 unknown masses", masses, "gcd and opposite-sign exclusion passed")
    for delta, h in [(Q(0), Q(4, 3)), (Q(3, 4), Q(125, 48))]:
        for x, y in [(0, Q(1, 3)), (Q(1, 3), Q(0)), (Q(3, 5), Q(-1, 7))]:
            candidate = bo.Seed(Q(1, 4), delta, h, x, 0, y, 2, 1)
            j = bo.observe(candidate)
            got = bo.recover(j)
            assert got == (candidate,), (candidate, got)
    print("All six stationary outer-radius cases passed including x=0")


def sharp():
    # The whole y interval is invisible through order 15 at this direction.
    def family(y):
        return bo.Seed(Q(1, 4), 0, Q(4, 3), 0, Q(1, 7), y, 2, -1)

    obs = [bo.observe(family(Q(j, 10))) for j in range(11)]
    assert len({j[:16] for j in obs}) == 1
    assert len({j[16] for j in obs}) == 11

    # The exceptional unequal direction has an actual reflected ambiguity.
    def reflect(sign):
        return bo.Seed(Q(1, 4), Q(3, 4), Q(125, 48), sign * s.sqrt(Q(3, 5)), 0, 0, 2, 1)

    a, b = [bo.observe(reflect(k)) for k in (1, -1)]
    assert a[:16] == b[:16] and a[16] != b[16]
    assert len(bo.recover(a, ratios=(Q(1, 4), Q(5, 4)))) == 1
    # Two open branches of the shorter, unknown-mass problem.
    # u here is sqrt(c^2+4r). The squared directional coefficient is
    # proportional to r^2 c^2 at x^2=1/3. Use two unequal r preimages.
    u = bo.u
    h = Q(125, 48)
    r = 1 - u**3 / h
    B = s.expand(r**2 * (u * u - 4 * r))
    u0 = Q(5, 4)
    b = s.simplify(B.subs(u, u0))
    d = s.Poly(B - b, u)
    assert s.gcd(d, d.diff()).degree() == 0
    sols = s.polys.polytools.intervals(d, eps=Q(1, 10**8))
    roots = []
    for (l, k), m in sols:
        if l <= 0 or k**3 >= h:
            continue
        assert m == 1 and l * l > 4 * (1 - l**3 / h)
        roots.append((l, k))
    assert len(roots) == 2
    assert any(l <= u0 <= k for l, k in roots)
    print(
        "Critical-angle matching families through 15, shorter unknown-mass branches",
        roots,
    )


def test():
    check_polynomials()
    unknown()
    sharp()
    physical_ks()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O so the checks run.")
    test()

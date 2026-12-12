"""Integer certificate for uniqueness at every known-mass spatial binary.

All rows are regenerated from the regular singular Newton equations. The
large second elimination uses a prime with a proved degree check and
characteristic-zero local factors, not an assumption that reduction to a
finite field preserves the set of solutions. See docs/drafts/binary_uniqueness.md.
"""

import sys
from pathlib import Path

import sympy as sp
from flint import fmpz_mpoly_ctx, nmod_mpoly_ctx
from sympy import Rational as Q

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.binary_observation import PARAMS, jet_polynomials

a, b, L, t, Z, p, q, W = sp.symbols("a b L t Z P Q W")
A, B, S, J = sp.symbols("A B S J")
R0 = Q(2, 75) / (a * b)
mass = (Z - 1) ** 2 - Q(75, 2) ** 2 * A * B * (4 * t + A * L**2) ** 3
prime = 1_000_000_007
integer = fmpz_mpoly_ctx.get(("l", "a", "s"))
residue = nmod_mpoly_ctx.get(("l", "a", "s"), prime)
ell, alpha, sigma = integer.gens()
safe = (alpha, sigma - alpha, ell, sigma, 7 * sigma - 12)


def row(polynomial, k):
    """Difference after homogeneity, common yaw constraint and sign swap."""
    ans = 0
    hi = (b + a) / 2
    lo = (b - a) / 2
    for (i, j, h, d, m, n, w, f), coef in sp.Poly(polynomial, *PARAMS).terms():
        if not coef:
            continue
        exponent = 2 * j + 6 * h + 3 * (m + n) + 6 * w + 2 * f - (k - 4)
        assert exponent % 4 == 0
        fac = (
            coef
            * Z ** (-i)
            * (a * L) ** j
            * (R0 * Z) ** h
            * (t * Z) ** (-exponent // 4)
            / R0
        )

        def term(x, x_other, sign, f=f, d=d, m=m, n=n, w=w):
            return (
                sign**f
                * x**d
                * p**m
                * (Q(5, 2) * p * x + q * x_other) ** n
                * (a * b * W + sign * Q(2, 5) * t * Z) ** w
            )

        ans += fac * (a * b) ** ((m + n) // 2) * (term(hi, lo, -1) - term(lo, hi, 1))
    num, den = sp.cancel(ans).as_numer_denom()
    assert len(sp.Poly(den, a, b, Z, t).terms()) == 1
    if num == 0:
        return sp.S(0)
    poly = sp.Poly(num, a, b)
    mi = min(i for i, j in poly.monoms())
    mj = min(j for i, j in poly.monoms())
    assert all((i - mi) % 2 == 0 and (j - mj) % 2 == 0 for i, j in poly.monoms())
    v = sum(
        c * A ** ((i - mi) // 2) * B ** ((j - mj) // 2) for (i, j), c in poly.terms()
    )
    return sp.Poly(v, A, B, L, t, Z, W, p, q).primitive()[1].as_expr()


def equations():
    d = {
        i: row(poly, i)
        for i, poly in enumerate(jet_polynomials(22))
        if 10 <= i <= 22 and i != 21
    }
    assert d[10] == d[11] == d[13] == 0
    assert (
        d[12]
        == 125 * A**2 * L
        + 375 * A * B * L
        - 300 * A * L
        + 72 * A
        + 72 * B
        + 88 * Z
        - 96
    )
    assert d[16].coeff(W) == -708246000 * A * B
    ze = sp.solve(d[12], Z)[0]
    we = sp.solve(d[16], W)[0]

    def core(val):
        expr = val.subs(W, we).subs(Z, ze).subs(t, J - A * L**2).subs(B, S - A)
        num, den = sp.fraction(sp.together(expr))
        den = sp.factor(den)
        assert (
            len(sp.Poly(den.subs(S, A + B).expand(), A, B, domain=sp.QQ).terms()) == 1
        )
        return num.expand()

    assert (
        core(d[14])
        == 5000 * A * L + 13125 * J * S - 22500 * J + 2500 * L * S - 6000 * L - 1008
    )
    return (
        {i: core(d[i]) for i in (14, 15, 17, 18, 19, 20, 22)} | {0: core(mass)},
        ze,
        we,
    )


def reduce_safe(v):
    """Only remove constants and factors explicitly nonzero on the branch."""
    assert v
    for f in safe:
        while True:
            div, rem = divmod(v, f)
            if rem:
                break
            v = div
    return v.primitive()[1]


def eliminate_first(d):
    """Clear the linear J equation and form necessary scalar equations."""
    target = sp.solve(d[14], J)[0]

    def raw(v):
        num, den = sp.fraction(sp.together(v.subs(J, target)))
        assert sp.rem(den, (7 * S - 12) ** sp.degree(den, S), S) == 0
        return sp.Poly(num, A, L, S, p, q, domain=sp.ZZ).primitive()[1].as_expr()

    def to_flint(v):
        coeffs = sp.Poly(v, L, A, S, domain=sp.ZZ)
        return integer.from_dict({mon: int(c) for mon, c in coeffs.terms()})

    def scalar(v):
        return reduce_safe(to_flint(raw(v)))

    m = scalar(d[0])
    stationary = [m] + [scalar(d[i].subs({p: 0, q: 0})) for i in (18, 20, 22)]
    rows = {
        i: {k: to_flint(c) for k, c in sp.Poly(raw(d[i]), p, q).terms()}
        for i in (15, 17, 18, 19, 20)
    }
    assert set(rows[15]) == set(rows[17]) == {(0, 1), (1, 0)}
    for i in (18, 19, 20):
        assert {sum(k) for k in rows[i]} == ({1, 3} if i == 19 else {0, 2})
    det = rows[15][1, 0] * rows[17][0, 1] - rows[15][0, 1] * rows[17][1, 0]
    moving = [reduce_safe(det), m]
    for j in (15, 17):
        v = rows[j][0, 1]
        w = -rows[j][1, 0]

        def val(i, n, v=v, w=w):
            return sum(
                (
                    coeff * v**a * w**b
                    for (a, b), coeff in rows[i].items()
                    if a + b == n
                ),
                integer.constant(0),
            )

        q0, q1 = val(18, 2), val(20, 2)
        h0, h1 = val(18, 0), val(20, 0)
        c3, c1 = val(19, 3), val(19, 1)
        moving.extend(
            reduce_safe(a)
            for a in (q0 * h1 - q1 * h0, q0 * c1 - c3 * h0, q1 * c1 - c3 * h1)
        )
    return stationary, moving


def to_mod(v):
    ans = residue.from_dict({k: int(x) % prime for k, x in v.terms()})
    assert ans.degrees() == v.degrees()
    return ans


def project(f, pairs):
    rows = []
    for i, j in pairs:
        assert min(f[i].degrees()[0], f[j].degrees()[0]) > 0
        r = f[i].resultant(f[j], 0)
        # Confirm at independent specializations using Sylvester determinants.
        check_elimination(f[i], f[j], r)
        rows.append(reduce_safe(r))
    return rows


def check_elimination(f, g, out):
    """Directly evaluate two integer polynomials at a,b and check Res_l."""
    from flint import fmpz_poly

    def univ(h, u, v):
        row = [0] * (int(h.degrees()[0]) + 1)
        for (i, j, k), c in h.terms():
            row[int(i)] += int(c) * u ** int(j) * v ** int(k)
        w = fmpz_poly(row)
        assert w.degree() == h.degrees()[0]
        return w

    for a0, s0 in ((2, -3), (3, 8)):
        left, right, value = [univ(h, a0, s0) for h in (f, g, out)]
        assert left.resultant(right) == value[0]


def at(v, d):
    """Set S=12/d and clear powers of d."""
    cfs = {}
    h = int(v.degrees()[2])
    for (k, i, j), c in v.terms():
        assert k == 0
        cfs[i] = cfs.get(i, 0) + int(c) * d ** (h - int(j)) * 12 ** int(j)
    return integer.from_dict({(0, i, 0): n for i, n in cfs.items()})


def common_factors(f, moving):
    """Prove divisibility in characteristic zero before reducing."""
    if moving:
        phi = 9065 * alpha**2 - 19509 * alpha + 5904
        assert phi.gcd(phi.derivative(1)).is_constant()
        assert at(f[0], 7).degrees()[1] == f[0].degrees()[1]
        assert not at(f[0], 7) % (phi**3)
        assert at(f[0], 7) % (phi**4)
        cur = f[0]
        for i in (3, 2, 1):
            assert not at(cur, 7) % phi**i
            cur = cur.derivative(2)
        assert all(not at(v, 7) % phi for v in f[1:])
    else:
        assert at(f[0], 7).gcd(at(f[1], 7)).primitive()[1] in (
            7 * alpha - 12,
            12 - 7 * alpha,
        )
        for v in f:
            assert not at(v, 7) % (7 * alpha - 12)
        assert at(f[0], 5).gcd(at(f[1], 5)).primitive()[1] in (alpha, -alpha)
        assert at(f[0], 5) % alpha**2
        cur = f[0]
        for _ in range(3):
            assert not at(cur, 5) % alpha
            cur = cur.derivative(2)
        for cur in f[1:]:
            for m in (2, 2, 1, 1, 1):
                assert not at(cur, 5) % alpha**m
                cur = cur.derivative(2)


def final_projection(f, moving):
    common_factors(f, moving)
    reduced = list(map(to_mod, f))
    # Check each finite-field second resultant at fresh points by
    # independent univariate evaluation.
    from flint import nmod_poly

    def testval(v, num):
        coeffs = [0] * (int(v.degrees()[1]) + 1)
        for (i, j, k), c in v.terms():
            assert i == 0
            coeffs[int(j)] = (coeffs[int(j)] + int(c) * pow(num, int(k), prime)) % prime
        result = nmod_poly(coeffs, prime)
        assert result.degree() == v.degrees()[1]
        return result

    g = None
    degrees = []
    for v in reduced[1:]:
        h = reduced[0].resultant(v, 1)
        assert h and h.degrees()[0] == h.degrees()[1] == 0
        for value in (29, 41):
            left, right, real = [testval(w, value) for w in (reduced[0], v, h)]
            assert left.resultant(right) == real[0]
        degrees.append(int(h.degrees()[2]))
        g = h if g is None else g.gcd(h)
    if moving:
        assert degrees == [873, 864, 834, 873, 864, 834]
        for w, degree, ad, shift in [(f[0], 27, 24, 21), (f[2], 34, 34, 25)]:
            assert w.total_degree() == degree and w.degrees()[1] == ad
            assert w.compose(ell, alpha + sigma, 2 * sigma).degrees()[2] == shift
        # Degree cap for Res_A(f0,f2) by the shifted Sylvester matrix.
        assert (
            34 * 27
            + 24 * 34
            - 34 * 24
            - (sum(range(16)) - sum(range(10)) - sum(range(7)))
            == 864
        )
        expect = (7 * sigma - 12) ** 6
    else:
        assert degrees == [1408, 1408, 1440]
        assert f[0].total_degree() == f[0].degrees()[1] == 32
        assert f[1].total_degree() == 44 and f[1].degrees()[1] == 38
        expect = (7 * sigma - 12) * (5 * sigma - 12) ** 5
    assert g.total_degree() == 6 and not g % to_mod(expect)
    print(
        "moving" if moving else "stationary",
        "resultant degrees",
        degrees,
        "exact gcd up to constants",
        expect,
    )


def certify():
    assert sp.isprime(prime)
    d, _, _ = equations()
    stationary, moving = eliminate_first(d)
    f = project(stationary, [(1, 2), (1, 0), (1, 3), (2, 3)])
    final_projection(f, False)
    g = project(moving, [(0, k) for k in range(1, 8)])
    final_projection(g, True)
    print("Moving case through degree 20 and alternate stationary check through 22 passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O so the checks run.")
    certify()

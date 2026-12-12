"""Exact normalized size records at a binary, including unknown masses.

See docs/drafts/binary_identification.md.  The regularized Newton series has
symbolic coefficients over Q.  For unknown masses the inverse accepts rational observations
with rational recovered |z|. It requires rational positive roots of its
elimination projections, checked by Sturm counts. Exceptional directions
and square roots of Gram entries need not be rational. With supplied ratios, exact real algebraic data are allowed. An unsupported
projection raises Unresolved, never an incomplete list.
"""

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product

import sympy as s
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

r, c, H, x, p, y, V, z, R, u = s.symbols("r c H x p y V z R u")
PARAMS = (r, c, H, x, p, y, V, z)


class Unresolved(ValueError):
    """The requested inverse is outside the implemented arithmetic chart."""


def _exact(value):
    value = s.sympify(value, strict=True)
    if (
        value.has(s.Float)
        or value.is_algebraic is not True
        or value.is_real is not True
    ):
        raise Unresolved("Use exact real algebraic input")
    return value


def _rational(value):
    v = s.cancel(_exact(value))
    if not v.is_Rational:
        raise Unresolved("This elimination step needs rational data")
    return v


def _sign(val):
    val = s.simplify(val)
    if val.is_zero is True:
        return 0
    if val.is_positive is True:
        return 1
    if val.is_negative is True:
        return -1
    raise Unresolved("Undecided algebraic sign")


@dataclass(frozen=True)
class Seed:
    """Invariant binary data. Body 1 is the heavier member of the pair."""

    r: s.Expr
    c: s.Expr
    H: s.Expr
    x: s.Expr
    p: s.Expr
    y: s.Expr
    V: s.Expr
    z: s.Expr

    def entries(self):
        return tuple(
            _exact(v)
            for v in (self.r, self.c, self.H, self.x, self.p, self.y, self.V, self.z)
        )

    def physical(self):
        r, c, H, x, p, y, V, _ = self.entries()
        return (
            min(_sign(r), _sign(1 - r), _sign(H)) > 0
            and _sign(c) >= 0
            and _sign((H * (1 - r)) ** 2 - (c * c + 4 * r) ** 3) == 0
            and min(
                _sign(1 - x * x),
                _sign(V - p * p),
                _sign(V - y * y),
                _sign((1 - x * x) * (V - p * p) - (y - x * p) ** 2),
            )
            >= 0
        )

    def masses(self, gravity, cusp):
        """Use the unscaled physical coefficient of |time|^(4/3)."""
        g, a = map(_exact, (gravity, cusp))
        if min(_sign(g), _sign(a)) <= 0 or not self.physical():
            raise ValueError("Bad data")
        r, c = self.entries()[:2]
        alpha = (1 + c / s.sqrt(c * c + 4 * r)) / 2
        beta = 1 - alpha
        total = (4 * a**3 / (81 * g * g * (alpha * beta) ** 3)) ** s.Rational(1, 5)
        return tuple(s.simplify(v * total) for v in (alpha, beta, r / (1 - r)))


@lru_cache(maxsize=8)
def jet_polynomials(n=16):
    """Expand X=s^2 U and Y in the basis (inner limit, outer limit, velocity).

    Multiplication of pairs represents reduction modulo w^2 = c w + r
    for the two outer offsets. Averaging projects onto the constant term.
    """
    if not isinstance(n, int) or n < 4:
        raise ValueError("Degree must be at least four")
    R, r, c, H, x, p, y, V, z = ring("r,c,H,x,p,y,V,z", QQ)
    # x=n.e, p=e.v, y=n.v, V=v.v
    Z = R.zero
    O = R.one
    E = (Z, Z, Z)
    L = (Z, Z)

    def scale(b, f):
        return tuple(v * f for v in b)

    def add(*args):
        return tuple(sum(r, Z) for r in zip(*args))

    def plus(v, w, t=1):
        return tuple(a + b * t for a, b in zip(v, w))

    def dot(b, f):
        return (
            sum((a * d for a, d in zip(b, f)), Z)
            + x * (b[0] * f[1] + b[1] * f[0])
            + y * (b[0] * f[2] + b[2] * f[0])
            + p * (b[2] * f[1] + b[1] * f[2])
            + (V - 1) * b[2] * f[2]
        )

    def mul(u, v):
        a, b = u
        d, f = v
        return (a * d + r * b * f, a * f + b * d + c * b * f)

    def sq(u, v, k):
        return sum((dot(u[j], v[k - j]) for j in range(k + 1)), Z)

    def spow(u, v, k):
        v[k] = sum(((-j - 2 * k) * u[j] * v[k - j] for j in range(1, k + 1)), Z) / (
            2 * k
        )

    def dpow(u, v, k):
        v[k] = scale(
            add(*(scale(mul(u[j], v[k - j]), -j - 2 * k) for j in range(1, k + 1))),
            QQ(1, 2 * k),
        )

    def prod(u, v, k):
        if k < 0:
            return E
        return add(*(scale(u[j], v[k - j]) for j in range(k + 1)))

    U = [E] * (n + 1)
    U[0] = (O, Z, Z)
    U[2] = (-z / 5, Z, Z)
    Y = [E] * (n + 1)
    Y[0] = (Z, O, Z)
    Y[3] = (Z, Z, O)
    g = [O] + [Z] * n
    s = [O] + [Z] * n
    d = [(O, Z)] + [L] * n
    D = [(O, Z)] + [L] * n
    h = [O] + [Z] * n
    b = [Z] * (n + 1)
    a = [O] + [Z] * n
    I = [O]
    for j in range(1, n + 1):
        if j >= 6:
            rhs = plus(prod(Y, h, j - 6), prod(U, b, j - 8), -r)
            Y[j] = scale(rhs, -2 * H / (j * (j - 3)))
        if j > 2:
            g[j] = sq(U, U, j)
            spow(g, s, j)
            rhs = scale(prod(U, s, j), -2)
            if j >= 6:
                rhs = plus(
                    rhs, plus(prod(Y, b, j - 4), prod(U, a, j - 6), -1), 2 * H * r
                )
            t = j * (j + 1)
            U[j] = plus(scale(rhs, QQ(1, t)), U[0], dot(rhs, U[0]) * 6 / (t * (t - 6)))
        g[j] = sq(U, U, j)
        spow(g, s, j)
        d[j] = (
            sq(Y, Y, j) + r * sq(U, U, j - 4),
            -2 * sq(U, Y, j - 2) + c * sq(U, U, j - 4),
        )
        dpow(d, D, j)
        h[j], b[j] = D[j]
        a[j] = h[j] + c * b[j]
        I.append(sq(Y, Y, j) + sq(U, U, j - 4))
    return tuple(q.as_expr() for q in I)


def observe(seed, n=16):
    """Coefficients through degree n in the normalized cube root of time."""
    if not seed.physical():
        raise ValueError("Infeasible binary state")
    vals = dict(zip(PARAMS, seed.entries(), strict=True))
    return tuple(s.cancel(v.xreplace(vals)) for v in jet_polynomials(n))


def _multipoles(j, f):
    # R=Hr and u^2=c^2+4r.  The D,K rows are affine in H.
    P = j[3] / 2
    V0 = j[6] + 2 * f / 5
    C = (7875 * j[10] / 8 - f**3) / 25
    D = s.expand(
        (
            32744250 * j[12]
            + 606375 * H * V0
            - 1819125 * H * P**2
            + 264600 * C * f
            - 6966 * f**4
        )
        / 551250
    )
    K = s.expand(
        (197071875 * j[14] + 1575000 * D * f + 22000 * C * f**2 - 9704 * f**5) / 590625
    )
    return P, V0, C, D, K


def projections(j, f, include_high=True):
    """Necessary polynomial equations in R, u, H.  Set H=R+u^3."""
    P, V0, C, D, K = _multipoles(j, f)
    A = (H * u**2 - 4 * R) * (R + C) * (5 * C - 4 * R) ** 2 - 27 * H * R * D**2
    B = (H * u**2 - 3 * R) * (35 * C**2 - 20 * R * C - 28 * R**2) - 9 * H * R * K
    rows = [A, B]
    if include_high:
        t = (R + C) / (3 * R)
        c2 = u**2 - 4 * R / H
        sig = D * 3 / (5 * C - 4 * R)
        xy = (5 * P * t - P + 91 * j[13] / (4 * R)) / 2
        for i in (15, 16):
            w = 0
            for (a, b, k), coef in s.Poly(
                (jet_polynomials()[i] - j[i]).subs(
                    {r: R / H, p: P, V: V0 + 2 * H / 9, z: f}
                ),
                x,
                c,
                y,
            ).terms():
                assert (a - b % 2 - k) % 2 == 0
                w += (
                    coef
                    * t ** ((a - b % 2 - k) // 2)
                    * sig ** (b % 2)
                    * c2 ** (b // 2)
                    * xy**k
                )
            # Extract a primitive numerator only by a constant.  Include
            # both exceptional factors even if algebra canceled them.
            num = s.cancel(w).as_numer_denom()[0]
            rows.append(num * (R + C) * (5 * C - 4 * R))
    return rows


def _positive_roots(rows, var):
    nonzero = [s.Poly(q, var, domain=s.QQ) for q in rows if q != 0]
    if not nonzero:
        raise Unresolved("Eliminant identically zero")
    d = nonzero[0]
    for f in nonzero[1:]:
        d = d.gcd(f)
    if d.degree() <= 0:
        return []
    d = d.sqf_part()
    known = [v for v in d.ground_roots() if v >= 0]
    if len(known) != d.count_roots(0, s.oo):
        raise Unresolved("Projection has nonrational positive roots")
    return [v for v in known if v > 0]


def _ratios(j, f, supplied):
    if supplied is not None:
        yield supplied
        return
    if j[3] != 0:
        h = -27 * j[9] / j[3]
        if h <= 0:
            return
        eq = [q.subs({H: h, R: h - u**3}) for q in projections(j, f, len(j) >= 17)]
        for v in _positive_roots(eq, u):
            yield h - v**3, v, h
    else:
        if len(j) < 17:
            raise Unresolved("Supply degree sixteen at a stationary outer radius")
        # Regular chart.  Exclude zero denominators from the projection
        # and handle the two special angles separately below.
        _, _, C, _, _ = _multipoles(j, f)
        rows = projections(j, f)
        regular = []
        factors = (R, u, R + u**3, R + C, 5 * C - 4 * R)
        for a in rows:
            b = s.Poly(a.subs(H, R + u**3), R, u, domain=s.QQ)
            if b.is_zero:
                continue
            for d in factors:
                divisor = s.Poly(d, R, u, domain=s.QQ)
                while b.rem(divisor).is_zero:
                    b = b.exquo(divisor)
            regular.append(b.as_expr())

        def project(var, other):
            univariate = [a for a in regular if not a.has(other)]
            others = [a for a in regular if a.has(other)]
            return _positive_roots(
                univariate
                + [s.resultant(a, b, other) for a, b in combinations(others, 2)],
                var,
            )

        for w, v in product(project(R, u), project(u, R)):
            yield w, v, w + v**3
        for w in (-C, 5 * C / 4):
            if w <= 0:
                continue
            for v in _positive_roots([q.subs({R: w, H: w + u**3}) for q in rows], u):
                yield w, v, w + v**3


def _seeds(j, f, w, v, h):
    if min(_sign(w), _sign(v), _sign(h - w)) <= 0 or _sign(h - w - v**3) != 0:
        return
    P, V0, C, D, K = _multipoles(j, f)
    T = s.simplify((w + C) / (3 * w))
    d2 = s.simplify(v**2 - 4 * w / h)
    if min(_sign(T), _sign(1 - T), _sign(d2)) < 0:
        return
    if _sign(w * (d2 + w / h) * (35 * T**2 - 30 * T + 3) - K.subs(H, h)) != 0:
        return
    delta = s.sqrt(d2)
    speed = V0 + 2 * h / 9
    for sig in (1, -1) if T != 0 and d2 != 0 else (1,):
        chi = sig * s.sqrt(T)
        if _sign(w * delta * chi * (5 * T - 3) - D.subs(H, h)) != 0:
            continue
        if chi != 0:
            yaw = (5 * P * T - P + 91 * j[13] / (4 * w)) / (2 * chi)
        else:
            if len(j) < 17:
                raise Unresolved("Perpendicular direction needs more rows")
            args = {r: w / h, c: delta, H: h, x: chi, p: P, y: 0, V: speed, z: f}
            if delta != 0:
                yaw = (
                    (jet_polynomials()[15].xreplace(args) - j[15])
                    * 63
                    / (2 * w * delta)
                )
            else:
                squared = (
                    (j[16] - jet_polynomials()[16].xreplace(args)) * 2600 / (73 * w)
                )
                if _sign(squared) < 0:
                    continue
                yaw = s.sqrt(squared)
        seed = Seed(w / h, delta, h, chi, P, s.simplify(yaw), speed, f)
        if seed.physical():
            predicted = observe(seed, len(j) - 1)
            if all(_sign(a - b) == 0 for a, b in zip(j, predicted, strict=True)):
                yield seed


def recover(coefficients, *, ratios=None):
    """Enumerate certified physical seeds matching all supplied coefficients.

    Include terms 0 through at least 14. With no ratios this uses no mass,
    velocity, angular momentum or energy hints. Optional ratios=(r,u) use
    r=m3/sum(m_i), u=sqrt(nu/mu) with the binary pair first.  A completed
    return exhausts real candidates. No claim that truncated records agree
    at later degrees. Failure of the arithmetic chart raises Unresolved.
    """
    read = _rational if ratios is None else _exact
    j = tuple(map(read, coefficients))
    if len(j) < 15:
        raise ValueError("Degree fourteen or higher required")
    if _sign(j[0] - 1) or _sign(j[4] - 1) or _sign(j[8]) < 0:
        raise ValueError("Not a normalized record")
    supplied = None
    if ratios is not None:
        ri, v = map(_exact, ratios)
        if not 0 < ri < 1 or v <= 0:
            raise ValueError("Invalid mass ratios")
        h = v**3 / (1 - ri)
        supplied = ri * h, v, h
    root = read(s.simplify(s.sqrt(175 * j[8])))
    seeds = []
    for f in (root, -root) if root else (root,):
        for w, v, h in _ratios(j, f, supplied):
            for seed in _seeds(j, f, w, v, h):
                if seed not in seeds:
                    seeds.append(seed)
    return tuple(seeds)

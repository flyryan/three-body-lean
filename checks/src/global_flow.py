"""A single regularized polynomial flow for the spatial three-body problem.

Inputs are ordinary Cartesian data. Edge order is (0,1), (1,2), (2,0).
The 27 compact coordinates are U[3,4], V[3,4], h, e and f. The two
quadratures are the square root of perimeter and the elapsed clock. No
edge switches, numerical decisions about collisions or energy-sign tests
are needed. See research/global_flow.md for conventions and proof.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache

from .planar_regularized import _Graph
from .spatial_regularized import (
    _dot as dot,
)
from .spatial_regularized import (
    _half_dq as L,
)
from .spatial_regularized import (
    _hopf as Q,
)
from .spatial_regularized import (
    _norm_squared as norm2,
)
from .validated_three_body import Interval as I
from .validated_three_body import _rational

EDGES = ((0, 1), (1, 2), (2, 0))
OTHERS = ((1, 2), (2, 0), (0, 1))
N = 29
BODIES = range(3)


def apply(u, v):
    return tuple(dot(row, v) for row in L(u))


def transpose(u, x):
    return tuple(dot(col, x) for col in zip(*L(u)))


def blocks(state):
    if len(state) != N:
        raise ValueError("A global state has 29 coordinates")
    return (
        tuple(state[i : i + 4] for i in (0, 4, 8)),
        tuple(state[i : i + 4] for i in (12, 16, 20)),
        *state[24:],
    )


def flatten(rows):
    return tuple(x for row in rows for x in row)


def vector_sum(rows):
    return tuple(sum(components) for components in zip(*rows))


def multiply(s, v):
    return tuple(x * s for x in v)


def diff(v, w):
    return tuple(x - y for x, y in zip(v, w, strict=True))


def _lift(x, r):
    # At least one radicand has a positive lower bound at sufficient precision.
    X, Y, Z = x
    p, m = (r + Z) / 2, (r - Z) / 2
    if max(p.lo, m.lo) <= 0:
        raise ValueError("Hopf section unresolved, increase precision")
    plus = p.lo >= m.lo
    root = (p if plus else m).sqrt()
    t = root.reciprocal() / 2
    zero = I.point(0, r.bits)
    return (root, zero, X * t, -Y * t) if plus else (X * t, Y * t, root, zero)


@dataclass(frozen=True)
class Data:
    masses: tuple
    gravity: F
    cstar: F
    alpha: tuple
    coeff: tuple
    C: I
    energy: I
    center: tuple
    drift: tuple
    state: tuple

    @property
    def bits(self):
        return self.C.bits

    def angular_momentum(self):
        """Enclose the constant spin at the ordinary starting point."""
        q = self.positions(self.state)
        p = self.velocities(self.state)
        return tuple(
            sum(
                m
                * (
                    (r[j] - self.center[j]) * (v[k] - self.drift[k])
                    - (r[k] - self.center[k]) * (v[j] - self.drift[j])
                )
                for m, r, v in zip(self.masses, q, p, strict=True)
            )
            for j, k in ((1, 2), (2, 0), (0, 1))
        )

    def positions(self, state):
        U, _, _, _, _, a, t = blocks(state)
        u = tuple(multiply(a, row) for row in U)
        edge = tuple(Q(row) for row in u)
        total = sum(self.masses)
        com = vector_sum((self.center, multiply(t, self.drift)))
        return tuple(
            vector_sum(
                (
                    com,
                    multiply(-self.masses[j] / total, edge[i]),
                    multiply(self.masses[k] / total, edge[k]),
                )
            )
            for i, (j, k) in enumerate(OTHERS)
        )

    def velocities(self, state):
        U, V, h, _, _, a, _ = blocks(state)
        if min(h.lo, a.lo) <= 0 or any(norm2(u).lo <= 0 for u in U):
            raise ValueError(
                "Physical velocity requires proved positive separation, scale and h"
            )
        p = tuple(
            multiply(
                I.point(2 * self.cstar / b, self.bits).sqrt()
                * (a * h * norm2(u)).reciprocal(),
                apply(u, v),
            )
            for u, v, b in zip(U, V, self.alpha)
        )
        return tuple(
            vector_sum((self.drift, multiply(1 / self.masses[i], diff(p[i - 1], p[i]))))
            for i in BODIES
        )


def prepare(positions, velocities, masses=(1, 1, 1), gravity=1, bits=160):
    """Lift rational data or enclosing dyadic boxes with positive gaps.

    The enclosure also works for an exact real supplied through nested boxes.
    A box straddling zero energy is fine. A gap whose positivity is unresolved
    requires a tighter input box or more fractional bits.
    """
    masses = tuple(map(_rational, masses))
    G = _rational(gravity)
    if len(masses) != 3 or min(*masses, G) <= 0:
        raise ValueError("Need three positive masses and G > 0")

    def point(x):
        if isinstance(x, I):
            return I.bounds(x.lower, x.upper, bits) if x.bits != bits else x
        return I.point(_rational(x), bits)

    def rows(data):
        if len(data) != 3 or any(len(row) != 3 for row in data):
            raise ValueError("Supply three 3-vectors")
        return tuple(tuple(map(point, row)) for row in data)

    q, v = rows(positions), rows(velocities)

    def mean(data):
        return vector_sum(multiply(m / sum(masses), x) for m, x in zip(masses, data))

    center, drift = mean(q), mean(v)
    vc = tuple(diff(row, drift) for row in v)
    p = tuple(multiply(m, row) for m, row in zip(masses, vc))
    edges = tuple(diff(q[j], q[i]) for i, j in EDGES)
    r = tuple(norm2(x).sqrt() for x in edges)
    if min(x.lo for x in r) <= 0:
        raise ValueError("Ordinary initial data require strictly positive gap bounds")
    R = sum(r)
    a = R.sqrt()
    u = tuple(_lift(x, d) for x, d in zip(edges, r))
    U = tuple(multiply(a.reciprocal(), row) for row in u)
    # B^T P = p, and sum_i r_i P_i = 0. A common shift leaves p fixed.
    temp = (multiply(-1, p[0]), p[2], (point(0),) * 3)
    shift = multiply(
        R.reciprocal(), vector_sum(multiply(d, z) for d, z in zip(r, temp))
    )
    P = tuple(diff(z, shift) for z in temp)
    alpha = tuple(1 / masses[i] + 1 / masses[j] for i, j in EDGES)
    c = tuple(G * masses[i] * masses[j] for i, j in EDGES)
    astar, cstar = max(alpha), max(c)
    C = point(8 / (astar * cstar)).sqrt()
    # g[i] corresponds to the interaction of the two edges other than i.
    g = tuple(
        -point(1 / (masses[(i + 2) % 3] ** 2 * alpha[j] * alpha[k])).sqrt()
        for i, (j, k) in enumerate(OTHERS)
    )
    d = tuple(point(z / astar).sqrt() for z in alpha)
    kappa = tuple(point(z / cstar) for z in c)
    E = sum(m * norm2(row) / 2 for m, row in zip(masses, vc)) - sum(
        b * z.reciprocal() for b, z in zip(c, r)
    )
    absE = I(
        0 if E.lo <= 0 <= E.hi else min(abs(E.lo), abs(E.hi)),
        max(abs(E.lo), abs(E.hi)),
        bits,
    )
    W = tuple(
        multiply(point(b / (2 * cstar)).sqrt(), transpose(z, y))
        for z, y, b in zip(u, P, alpha)
    )
    h = (1 + sum(map(norm2, W)) + absE * R / cstar).sqrt().reciprocal()
    V = tuple(multiply(h, row) for row in W)
    e = E * R * h.square() / cstar
    f = absE * R * h.square() / cstar
    return Data(
        masses,
        G,
        cstar,
        alpha,
        d + g + kappa,
        C,
        E,
        center,
        drift,
        flatten(U) + flatten(V) + (h, e, f, a, point(0)),
    )


def field(state, coeff, clock_scale=1):
    """Generic scalar function, including over exact polynomials or intervals.

    clock_scale=C gives physical t. Taking it equal to 1 gives t/C.
    """
    U, V, h, e, f, a, _ = blocks(state)
    d, g, kappa = coeff[:3], coeff[3:6], coeff[6:]
    rho = tuple(map(norm2, U))
    Z = tuple(map(apply, U, V))
    K = tuple(norm2(v) - h * h * k for v, k in zip(V, kappa))
    X, Y = [], []
    for i, (j, k) in enumerate(OTHERS):
        r = rho[j] * rho[k]
        A = rho[j] * K[k] + rho[k] * K[j] + dot(Z[j], Z[k]) * g[i] * 2 - e * r
        B = vector_sum(
            (multiply(rho[k] * g[k] * 2, Z[j]), multiply(rho[j] * g[j] * 2, Z[k]))
        )
        X.append(vector_sum((multiply(r * 2, V[i]), transpose(U[i], B))))
        Y.append(diff(multiply(-2 * A, U[i]), transpose(V[i], B)))
    delta = vector_sum((*map(apply, X, V), *map(apply, U, Y)))
    P = tuple(multiply(b, x) for b, x in zip(d, X))
    D = tuple(multiply(b, diff(y, transpose(u, delta))) for u, y, b in zip(U, Y, d))
    gamma = sum(map(dot, U, P))
    chi = sum(map(dot, V, D)) + f * gamma
    Udot = tuple(diff(p, multiply(gamma, u)) for p, u in zip(P, U))
    Vdot = tuple(diff(w, multiply(chi, v)) for w, v in zip(D, V))
    return (
        flatten(Udot)
        + flatten(Vdot)
        + (
            -chi * h,
            2 * (gamma - chi) * e,
            2 * (gamma - chi) * f,
            gamma * a,
            a * a * a * h * rho[0] * rho[1] * rho[2] * clock_scale,
        )
    )


@lru_cache(maxsize=8)
def graph(coeff, clock_scale=1):
    builder = _Graph(coeff[0].bits)
    state = tuple(builder.node("input", i) for i in range(N))
    outputs = field(state, coeff, clock_scale)
    return tuple(builder.nodes), tuple(x.index for x in outputs)


def projective(data):
    """The 30 globally bounded coordinates of the single-series theorem."""
    if data.bits < 16:
        raise ValueError("Increase precision")
    # Enclose 2^(-1/6) directly without any floating-point roots.
    lo, hi = 0, 1 << data.bits
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if 2 * mid**6 <= 1 << (6 * data.bits):
            lo = mid
        else:
            hi = mid
    p = I(lo, hi, data.bits)
    return data.state[:27] + (p, p, I.point(0, data.bits))


def compact_field(y, coeff):
    """Polynomial field in (U,V,h,e,f,p,u,z). Includes bounded scale and clock."""
    if len(y) != 30:
        raise ValueError("30 projective coordinates required")
    p, u, z = y[-3:]
    # A=1 and clock_scale=1 give gamma and h*Pi without division.
    values = field(y[:27] + (1, 0), coeff)
    gamma = values[-2]
    k = values[-1] * u * u * u
    lam = gamma * u * u * u * u * u * u + z * k / 3
    return values[:27] + (-lam * p, (gamma - lam) * u, k - 3 * lam * z)


def unproject(data, y):
    p, u, z = y[-3:]
    if p.lo <= 0:
        raise ValueError("Projective denominator unresolved")
    inv = p.reciprocal()
    a0 = data.state[-2]
    a = u * inv * a0
    t = z * data.C * (inv * a0) * (inv * a0) * (inv * a0)
    return y[:27] + (a, t)

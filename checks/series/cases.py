"""Exact regularized initial states for the coefficient tests."""

from dataclasses import dataclass

from equations import (
    LT,
    Data,
    I,
    add,
    body_velocity,
    dot,
    flatten,
    hopf,
    require,
    scale,
)
from flint import fmpq as Q


def vec(*x):
    return tuple(Q(t) for t in x)


def centered(M, u, w, h):
    phase = flatten(u) + flatten(w) + (Q(0),)
    z = scale(h, phase) + (h,)
    require(dot(z, z) == 1 and h > 0, "invalid normalization")
    require(
        all(type(a) is Q for a in z + M.m + (M.e, M.G, M.width)),
        "unexpected inexact number",
    )
    return z


@dataclass(frozen=True)
class Example:
    label: str
    system: Data
    initial: tuple
    contact: int | None


def ordinary():
    # Edge squares under the Hopf map have lengths proportional to 3, 6, 7.
    u = vec(0, -1, -1, -1), vec(1, -1, -2, 0), vec(1, 2, -1, 1)
    r = [dot(v, v) for v in u]
    require(r == [3, 6, 7] and add(*map(hopf, u)) == (0, 0, 0), "scalene closure")
    p = (Q(1, 12), Q(1, 16), Q(1, 12)), (Q(-1, 10), Q(1, 12), Q(-1, 15))
    P = p + (scale(-1 / r[2], add(scale(r[0], p[0]), scale(r[1], p[1]))),)
    w = tuple(scale(2, LT(u[i], P[i])) for i in I)
    # A rational stereographic scale keeps h, masses and energy rational.
    S = sum(dot(v, v) for v in u + w)
    a = Q(1, 8)
    h = (1 - S * a * a) / (1 + S * a * a)
    b = 2 * a / (1 - S * a * a)
    u, w = (tuple(scale(b, v) for v in t) for t in (u, w))
    m = vec(1, 2, 5)
    base = Data(m, Q(1), Q(0))
    V = body_velocity(base, P)
    E = sum(m[i] * dot(V[i], V[i]) / 2 - base.c[i] / dot(u[i], u[i]) for i in I)
    M = Data(m, Q(1), E)
    # All edges lie in y+2z=0, and the relative velocities do not.
    require(V[1][1] + 2 * V[1][2] != V[0][1] + 2 * V[0][2], "not spatial")
    return Example("scalene", M, centered(M, u, w, h), None)


def binary(i):
    j, k = (i + 1) % 3, (i + 2) % 3
    m = vec(1, 2, 5)
    u, w = [None] * 3, [None] * 3
    u[i], u[j], u[k] = vec(0, 0, 0, 0), vec(1, 1, 0, 0), vec(0, 0, 1, 1)
    P = scale(Q(1, 8), vec(1, 2, 1))
    w[i] = scale(Q(11, 20), vec(1, 2, 4, 2))
    w[j] = scale(2, LT(u[j], P))
    w[k] = scale(-2, LT(u[k], P))
    G = (1 / m[i] + 1 / m[j]) * dot(w[i], w[i]) / (8 * m[i] * m[j])
    M = Data(m, G, vec(-2, 0, 3)[i])
    return Example(
        "binary" + str(i + 1) + str(j + 1), M, centered(M, u, w, Q(4, 15)), i
    )


def examples():
    return [ordinary()] + [binary(i) for i in I]

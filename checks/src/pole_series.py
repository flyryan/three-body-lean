"""Mass constants and equilateral shape coordinates for the lineup check."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F

from .validated_three_body import Interval as I, UnverifiedStep, _rational


def mag(x):
    return max(-x.lo, x.hi)


@dataclass(frozen=True)
class System:
    masses: tuple
    gravity: F
    mu: F
    nu: F
    beta: tuple
    c: tuple
    pole: tuple
    kappa: I

    @property
    def bits(self):
        return self.kappa.bits


def system(masses, gravity=1, bits=384):
    m = tuple(map(_rational, masses))
    G = _rational(gravity)
    if len(m) != 3 or min(*m, G) <= 0:
        raise ValueError("Three positive masses and positive gravity required")
    w = (m[0] * m[1], m[0] * m[2], m[1] * m[2])
    M = sum(m)
    mu = m[0] * m[1] / (m[0] + m[1])
    nu = m[2] * (m[0] + m[1]) / M
    p = m[1] / (m[0] + m[1])
    l2 = M / sum(w)
    A = I.point(1 / mu, bits).sqrt()
    B = I.point(1 / nu, bits).sqrt()
    beta = tuple(
        ((a.square() - b.square()) / (2 * l2), a * b / l2)
        for a, b in ((A, I.point(0, bits)), (A * p, B), (A * (p - 1), B))
    )
    c = tuple(I.point(1 / l2, bits).sqrt() * G * z for z in w)
    x0 = I.point(2 * mu * l2 - 1, bits)
    x1 = I.point(mu * nu, bits).sqrt() * (2 * l2) * (F(1, 2) - p)
    a = (1 - x0.square() - x1.square()).sqrt()
    if a.lo <= 0:
        raise UnverifiedStep("Pole chart unresolved")
    return System(m, G, mu, nu, beta, c, (x0, x1, a), sum(c))

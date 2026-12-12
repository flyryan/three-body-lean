"""A one-parameter family of complete, zero-spin close-to-isosceles motions.
See docs/drafts/near_isosceles.md. The independent variable is regularized time.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from functools import cached_property

from . import lineup as lu
from .planar_regularized import _Graph
from .validated_three_body import Interval as I

SPEED = F(77, 20)
ENERGY = SPEED**2 / 3 - 5
N = 13


@dataclass(frozen=True)
class Tilt:
    bits: int = 196

    def fields(self, t):
        a, b, _c, _d, X, Y, P, Q, k, U, z, _time, f = t
        l = a * a + f * b * b
        x = a * a - f * b * b
        y = 2 * a * b
        S = Y * Y + f * X * X + l * l * F(1, 4)
        T = x * X + y * Y
        h = ENERGY - (f * P * P + Q * Q) * F(1, 3) + U * k
        M = U * k * k * (2 * S * k - 1) * F(1, 4)
        D = T * z * k * k * (2 * S * k + 1)
        return (l, x, y, S, T, h, M, D)

    def rhs(self, t):
        a, b, c, d, X, Y, P, Q, k, _U, z, _time, f = t
        l, x, y, S, T, h, M, D = self.fields(t)
        A = l * P
        B = l * Q
        dS = 2 * (Y * B + f * X * A) + l * (a * c + f * b * d)
        dT = 2 * (a * c - f * b * d) * X + x * A + 2 * (c * b + a * d) * Y + y * B
        v = S * dS - f * T * dT
        dU = z * (dS + k * v)
        q = h - l * l * M
        return (
            c,
            d,
            q * a + f * l * D * (a * X + b * Y),
            q * b + l * D * (a * Y - f * b * X),
            A,
            B,
            l * (-6 * M * X + F(3, 2) * D * x),
            l * (-6 * M * Y + F(3, 2) * f * D * y),
            -k * k * k * v,
            dU,
            -z * z * dU,
            l,
            0 * f,
        )

    @cached_property
    def graph(self):
        g = _Graph(self.bits)
        values = self.rhs(tuple(g.node("input", i) for i in range(N)))
        return tuple(g.nodes), tuple(y.index for y in values)

    flow = lu.Equations.flow

    def run(self, start, end, f0, f1, step, order=34, parts=14, guard=5, initial=None):
        def pt(a):
            return I.point(a, self.bits)

        if initial is None:
            if start:
                raise ValueError("Missing initial state")
            state = [pt(x) for x in (1, 1, 0, 0, 0, 0, 0, SPEED, 4, 1, 1, 0, 0)]
            state[12] = I.bounds(f0, f1, self.bits)
            state[0] = (1 - state[12]).sqrt()
        else:
            state = initial
        center = list(map(lu.point_ulp, state))
        err = tuple(p.hi - x for p, x in zip(state, center))
        result, boxes, errors = self.flow(
            end - start, step, order, [center], err, parts, guard, transport=True
        )
        endpoint = tuple(I(x - y, x + y, self.bits) for x, y in zip(result[0], errors))
        hulls = [
            tuple(I(q - r, q + r, self.bits) for q, r in zip(row[::2], row[1::2]))
            for row in boxes
        ]
        return endpoint, hulls

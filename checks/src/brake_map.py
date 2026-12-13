"""Compute first syzygies and their limits at initially flat triangles.

F is the 2 by 2 fundamental matrix on the right of the two ordinary edges.
This chart stops before binary collision. A certified sign change of det F
at an ordinary point is needed. Exact collinear input asks for the continuous
boundary map (first transverse focus), not a first line-up of the line itself.
"""

from dataclasses import dataclass
from fractions import Fraction as F

from .collapse_action import dynamics
from .global_taylor import integrate_graph
from .planar_regularized import _Graph
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


def determinant(y):
    a, b, c, d = y[:4]
    return a * d - b * c


def slope(y):
    a, b, c, d, u, v, w, z = y[:8]
    return a * z + u * d - b * w - v * c


def inner(H, p, q):
    x, y, z = H
    a, b = p
    c, d = q
    return a * c * x + (a * d + b * c) * y + b * d * z


def target_gram(H, state):
    a, b, c, d = state[:4]
    l, r = (a, c), (b, d)
    return inner(H, l, l), inner(H, l, r), inner(H, r, r)


def field(y, H, C, c):
    # F'' = - F L C, L = sum (G m_i m_j) r_ij^-3 l_ij l_ij^t
    a, b, d, e, r, s, u, v, A, B, D = y
    l, m, n = C
    k = A * A * A * c[0]
    j = B * B * B * c[1]
    h = D * D * D * c[2]
    aa, ab, ba, bb = (
        (k + h) * l - h * m,
        (k + h) * m - h * n,
        (j + h) * m - h * l,
        (j + h) * n - h * m,
    )
    return (
        r,
        s,
        u,
        v,
        -a * aa - b * ba,
        -a * ab - b * bb,
        -d * aa - e * ba,
        -d * ab - e * bb,
        -A * A * A * inner(H, (a, d), (r, u)),
        -B * B * B * inner(H, (b, e), (s, v)),
        -D * D * D * inner(H, (a - b, d - e), (r - s, u - v)),
    )


def data(gram, masses, gravity, bits):
    if type(bits) is not int or bits < 32:
        raise ValueError("Use at least 32 bits")
    x, y, z = tuple(map(_rational, gram))
    gaps = (x, z, x + z - 2 * y)
    if x * z < y * y or min(gaps) <= 0:
        raise ValueError(
            "A physical Gram matrix with three strictly positive gaps is required"
        )
    # Keep the physical coordinate along the base, even for the flat
    # limit. This congruence avoids cancellation of large Jacobian entries.
    # Initial fundamental matrix is [[1,s],[0,1]], of determinant one.
    shear = y / x
    metric = (x, F(0), z - y * y / x)
    _, C, c = dynamics(masses, gravity)
    builder = _Graph(bits)
    state = tuple(builder.node("input", i) for i in range(11))
    out = field(state, metric, C, c)
    init = tuple(I.point(i, bits) for i in (1, shear, 0, 1, 0, 0, 0, 0)) + tuple(
        I.point(g, bits).sqrt().reciprocal() for g in gaps
    )
    return (
        metric,
        tuple(builder.nodes),
        tuple(w.index for w in out),
        init,
        sum(b * k for b, k in zip(init[-3:], c)),
    )


@dataclass(frozen=True)
class Arrival:
    time: I
    potential: I
    gram: tuple
    velocity_matrix: tuple
    determinant_slope: I
    boundary: bool
    steps: int
    attempts: int

    def rescale(self, potential=1):
        """Return (duration, Gram entries) after scaling to the chosen release U."""
        potential = _rational(potential)
        if potential <= 0:
            raise ValueError("Positive release potential required")
        c = self.potential / potential
        return self.time * c * c.sqrt(), tuple(a * c.square() for a in self.gram)


def first_contact(
    gram,
    masses,
    gravity=1,
    *,
    width=F(1, 64),
    order=36,
    bits=192,
    max_steps=256,
    rounds=65,
    pieces=2,
    guard_bits=32,
    defect_bits=None,
):
    """Strict first det F root by a validated unconstrained initial value problem.

    The return for rank one is a transverse focus. At a binary or total first
    contact this ordinary chart can run out of steps and has no positive answer.
    """
    H, nodes, out, y, potential = data(gram, masses, gravity, bits)
    x, b, z = gram
    if defect_bits is None:
        defect_bits = min(bits // 2, order * 5 // 2)
    width = _rational(width)
    if width <= 0 or rounds < 0:
        raise ValueError("Use a positive width and a nonnegative depth")
    if x == z == 2 * b:
        raise UnverifiedStep("The equilateral drop goes straight to total collision")
    t = F(0)
    done = 0
    for attempts in range(1, max_steps + 1):
        try:
            (step,) = integrate_graph(
                nodes, out, y, width, 1, order, pieces=pieces, guard_bits=guard_bits
            )
        except UnverifiedStep:
            width /= 2
            continue
        if max(step.residuals) > 1 << (bits - defect_bits):
            width /= 2
            continue
        whole = step.box()
        first = determinant(step.box(0, 0))
        last = determinant(step.endpoint())
        if first.lo <= 0:
            raise UnverifiedStep("Left sign unresolved")
        if determinant(whole).lo > 0 or (slope(whole).hi < 0 and last.lo > 0):
            y = step.endpoint()
            t += width
            done += 1
            continue
        if last.hi < 0 and slope(whole).hi < 0:
            lo, hi = F(0), F(1)
            for _ in range(rounds):
                m = (lo + hi) / 2
                value = determinant(step.box(m, m))
                if value.hi < 0:
                    hi = m
                elif value.lo > 0:
                    lo = m
                else:
                    break
            at = step.box(lo, hi)
            g = target_gram(H, at)
            if min(g[0].lo, g[2].lo, (g[0] + g[2] - 2 * g[1]).lo) <= 0:
                raise UnverifiedStep("Unresolved endpoint gaps")
            shear = F(b, x)
            r, s, u, v = at[4:8]
            return Arrival(
                I.bounds(t + lo * width, t + hi * width, bits),
                potential,
                g,
                (r - shear * u, s - shear * v, u, v),
                slope(whole),
                x * z == b * b,
                done + 1,
                attempts,
            )
        width /= 2
    raise UnverifiedStep("Ordinary first contact unresolved within budget")

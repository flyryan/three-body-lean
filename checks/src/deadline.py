"""Isosceles near misses at the exact deadline of a reference collapse.

Masses (1,1,a), G=1, unit initial mass radius, fixed energy and spin zero.
This computes the reference height and clock by a polynomial residual
test. At the perturbed launch it uses a binary-regularized IVP and a
permanent exterior estimate. No variable here is an outgoing prescription
*at* a total collision. See research/zero_deadline.md.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache

from . import global_taylor as gt
from . import isosceles_collapse as iso
from .isosceles_turn import conv, mag
from .planar_regularized import _Graph
from .real_bounds import log
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


def _product(p, q):
    return [conv(p, q, j) for j in range(len(p) + len(q) - 1)]


def _derivative(p):
    return [j * x for j, x in enumerate(p) if j]


def _bound(p, x, j=0):
    return sum(mag(z) * x**i for i, z in enumerate(p[j:]))


def _square_root(a, n):
    v = [I.point(1, a[0].bits)]
    for j in range(1, n + 1):
        v.append(((a[j] if j < len(a) else 0) - conv(v, v, j)) / 2)
    return v


def _polynomial(p, x):
    y = p[-1]
    for t in reversed(p[:-1]):
        y = t + x * y
    return y


def seed(a, bits=384, n=72, x=F(1, 64)):
    """Ejection approaching the first alignment from above, including t/r^1.5."""
    a, x = map(_rational, (a, x))
    if a <= 0 or not 0 < x <= F(1, 64) or n < 4:
        raise ValueError(
            "Positive apex mass, a small angular offset and degree >= 4 required"
        )

    def pt(b):
        return I.point(b, bits)

    sl2 = 3 * a / (2 + 4 * a)
    sl = pt(sl2).sqrt()
    cl = pt(1 - sl2).sqrt()
    g0 = 2 * (sl * cl).reciprocal()
    g = [g0, -2 * sl2 * g0, sl2 * g0]
    C = pt(2 / (1 - sl2)).sqrt()
    A = _square_root([pt(1), pt(-2 * sl2), pt(sl2)], n)
    B = _square_root([pt(1), pt(F(-3, 2)), pt(F(3, 4))], n)
    inv = [pt(1)]
    for j in range(1, n + 1):
        inv.append(-conv(B, inv, j))
    potential = [C * (A[j] + 2 * a * conv(A, inv, j)) for j in range(n + 1)]
    P = [potential[0].sqrt(), pt(0)]
    P.append(
        ((P[0].square() + 4 * g0.square() * potential[2]).sqrt() - P[0])
        * (4 * g0.square()).reciprocal()
    )
    Q = [pt(0), 2 * g0 * P[2]]
    for j in range(3, n + 1):
        Q.append((j - 1) * P[j - 1] * g[1] + (j - 2) * P[j - 2] * g[2])
        P.append(
            (potential[j] - conv(P, P, j) - conv(Q, Q, j))
            * (2 * P[0] + 2 * j * g0 * Q[1]).reciprocal()
        )
        Q[-1] += j * g0 * P[-1]
    Q = _product(g, _derivative(P))
    D = [F(2, 3) * P[0].reciprocal()]
    L = _product(g, Q)
    for j in range(1, n + 1):
        D.append(
            -(3 * conv(P, D, j) + (conv(L, _derivative(D), j) if j > 1 else 0))
            * (3 * P[0] + j * L[1]).reciprocal()
        )
    # Outward residual bounds on a real interval for both polynomials.
    r = [
        (potential[j] if j <= n else pt(0)) - conv(P, P, j) - conv(Q, Q, j)
        for j in range(2 * len(Q) - 1)
    ]
    assert r[0].contains(0) and r[1].contains(0) and potential[1].contains(0)
    tail = 2 * C.upper * (1 + 4 * a) * (4 * x) ** (n + 1) / ((1 - 4 * x) * x**2)
    defect = _bound(r, x, 2) + tail
    slope = Q[1].lower - x * _bound(Q, x, 2)
    if not (slope > 0 and P[0].lower > x * _bound(P, x, 1)):
        raise UnverifiedStep("Seed sign or angular slope unresolved")
    dv = defect / (2 * slope)
    dz = (defect + dv * (2 * _bound(P, x) + dv * x * x)) / slope
    clock = [
        conv(L, _derivative(D), j) + 3 * conv(P, D, j) - 2 * int(j == 0)
        for j in range(len(L) + n - 1)
    ]
    dt = (
        _bound(clock, x)
        + _bound(g, x) * dz * x * _bound(_derivative(D), x)
        + 3 * dv * x * x * _bound(D, x)
    ) / (3 * P[0].lower)
    v = _polynomial(P, x) + I.bounds(-dv * x * x, dv * x * x, bits)
    d = _polynomial(D, x) + I.bounds(-dt, dt, bits)
    tan = (1 - x) * sl * cl.reciprocal()
    c = (1 + tan.square()).sqrt().reciprocal()
    s = tan * c
    h = (1 + s.square() * 2 / a).sqrt().reciprocal()
    w = -(pt(2).sqrt() * (c.reciprocal() + 4 * a * h) - v.square()).sqrt()
    return s, c, w, v, c.reciprocal(), h, d


def _graph(y, rhs):
    g = _Graph(y[0].bits)
    out = rhs(tuple(g.node("input", i) for i in range(len(y))))
    return tuple(g.nodes), tuple(z.index for z in out)


@dataclass(frozen=True)
class Start:
    mass: F
    sine: I
    cosine: I
    speed: I
    deadline: I
    slope: I
    cells: int

    @property
    def apex(self):
        return (
            I.point((2 + self.mass) / (2 * self.mass), self.sine.bits).sqrt()
            * self.sine
        )

    @property
    def base(self):
        return I.point(2, self.sine.bits).sqrt() * self.cosine

    @property
    def normalized_height(self):
        return self.apex * self.base.reciprocal()


@lru_cache(maxsize=16)
def fold(
    a, *, bits=384, n=72, width=F(1, 36), order=72, signed=20, duration=F(5), rounds=300
):
    a, width, duration = map(_rational, (a, width, duration))
    y = seed(a, bits, n)
    rt = I.point(2, bits).sqrt()

    def field(state):
        rhs = list(iso.shape_field(state, rt))
        rhs[5] = rhs[5] * (1 / a)
        return rhs

    cells = gt.integrate_graph(
        *_graph(y, field),
        y,
        width,
        int(duration / width),
        order,
        guard_bits=10,
        signed_order=signed,
        block=20,
    )
    # The angular acceleration and ds/dtau have the same formulas
    # for every apex mass when h=(1+2*s^2/a)^(-1/2) is included.
    align = iso.locate(cells, 0, 0, rounds=rounds)
    turns = iso.locate(cells, 2, 0, rounds=rounds)
    if not (
        align
        and turns
        and 0 < align[0].right < turns[0].left
        and (len(align) == 1 or turns[0].right < align[1].left)
        and turns[0].orientation == -1
    ):
        raise UnverifiedStep("Unresolved first turn after first alignment")
    s, c, _, v, A, h, d = turns[0].state
    # Reflect to the positive height. The parameter is incoming angular speed.
    vtheta = rt * ((-s) * A.square() / 2 + 4 * s * c * h.square() * h)
    td = (1 - F(3, 2) * v * d) * (-vtheta).reciprocal()
    if not (c.lo > 0 and s.hi < 0 and v.lo > 0 and d.lo > 0 and td.hi < 0):
        raise UnverifiedStep("Fold sign unresolved")
    return Start(a, -s, c, v, d, td, len(cells))


def equilateral(a=1, bits=384):
    a = _rational(a)
    if a <= 0:
        raise ValueError("Positive mass required")
    s = I.point(3 * a / (2 + 4 * a), bits).sqrt()
    c = (1 - s.square()).sqrt()
    ell = (2 * I.point((1 + 2 * a) ** 3 / (2 + a), bits).sqrt()).sqrt()
    return Start(a, s, c, ell, F(2, 3) * ell.reciprocal(), I.point(0, bits), 0)


def initial(start, w):
    a = start.mass
    s, c = start.sine, start.cosine
    bits = s.bits
    v = -(start.speed.square() - w * w).sqrt()
    h = (1 + 2 * s.square() / a).sqrt().reciprocal()
    y = (s, c, c * w, v, h, I.point(1, bits), I.point(0, bits))
    rt = I.point(2, bits).sqrt()

    def field(state):
        s, c, z, v, h, b, _ = state
        return (
            c * z,
            -s * z,
            -s * (rt / 2)
            - s * c * h * (4 * a * rt)
            + s * c * v * v
            - s * c * c * c * h * h * h * (4 * rt)
            - c * v * z * F(1, 2),
            c * h * (2 * a * rt) + rt / 2 - c * v * v * F(1, 2),
            s * c * z * h * h * h * (-2 / a),
            b * v * c * F(1, 2),
            b * b * b * c,
        )

    return y, _graph(y, field)


def _hull(lo, hi):
    if lo.bits != hi.bits:
        raise ValueError("Precision mismatch")
    return I(lo.lo, hi.hi, lo.bits)


def _turn(cell, rounds):
    if not (cell.box(0, 0)[3].hi < 0 and cell.endpoint()[3].lo > 0):
        raise UnverifiedStep("Need an interior sign change")
    a, b = F(0), F(1)
    for _ in range(rounds):
        t = (a + b) / 2
        v = cell.box(t, t)[3]
        if v.hi < 0:
            a = t
        elif v.lo > 0:
            b = t
        else:
            break
    s, c, z, v, h, r, t = cell.box(a, b)
    if r.lo <= 0:
        raise UnverifiedStep("Unresolved positive size")
    return r.square(), t


@dataclass(frozen=True)
class Test:
    radial: I
    velocity: I
    base: I
    binaries: int
    remainder: I
    time: I


def exterior(a, state, deadline):
    s, c, z, v, h, b, t = state
    if b.lo <= 0 or v.lo <= 0 or (deadline - t).lo <= 0 or s.contains(0):
        return None
    nu = 2 * a / (2 + a)
    scale = I.point(1 / nu, b.bits).sqrt() * iso.sign(s)
    y = scale * s * b.square()
    vy = scale * (v * s + z) * b.reciprocal()
    w = vy.square() - 2 * (2 + a) * y.reciprocal()
    if w.lo <= 0 or vy.lo <= 0:
        return None
    # The exterior speed is decreasing, and its square remains above w.
    lower = w.sqrt()
    bound = _hull(lower, vy)
    elapsed = deadline - t
    base = (nu * w / 2).reciprocal()
    inv = y.reciprocal()
    vinf = (w + (2 + a) * inv * (base * inv).square() / 4).sqrt()
    delay = (2 + a) * w.reciprocal() * log(1 + elapsed * lower * inv)
    upper = y + elapsed * vinf + delay
    outer = _hull(y + elapsed * lower, upper)
    size = (nu * outer.square() + I(0, base.hi, b.bits).square() / 2).sqrt()
    count = elapsed.lower // (2 * (base * base.sqrt()).upper)
    return Test(size, bound, base, max(0, count - 1), elapsed, t)


@dataclass(frozen=True)
class Reading:
    cells: int
    minimum: I
    at_minimum: I
    contacts: int
    test: Test


def perturb(
    start,
    w,
    *,
    width=F(1, 40),
    order=64,
    signed=17,
    block=32,
    limit=3200,
    cutoff=None,
    horizon=None,
    rounds=128,
    on_cells=None,
):
    """Unit-radius start, at a requested physical time, defaulting to reference T.

    Returns a positive lower bound on completed base contacts and a
    guaranteed radial interval. The future binary count is a lower bound.
    """
    a = start.mass
    horizon = start.deadline if horizon is None else horizon
    if not isinstance(w, I):
        w = I.point(w, start.sine.bits)
    if not isinstance(horizon, I) or horizon.bits != start.sine.bits or horizon.lo <= 0:
        raise ValueError("Need a positive interval at matching precision")
    width = _rational(width)
    if limit < 1 or block < 1 or width <= 0:
        raise ValueError("Use a positive solver budget")
    if cutoff is None:
        cutoff = start.speed.upper * F(5, 4)
    cutoff = _rational(cutoff)
    y, graph = initial(start, w)
    minimum = None
    # On either exterior meridian sector only the base binary can change
    # the sign of outward speed to inward. Each test is made at ordinary
    # times. The witness must not leave the sector between tests.
    sl = equilateral(a, start.sine.bits).sine
    segments = 0
    waiting = 0
    for begin in range(0, limit, block):
        cells = gt.integrate_graph(
            *graph,
            y,
            width,
            min(limit - begin, block),
            order,
            guard_bits=9,
            signed_order=signed,
        )
        if on_cells is not None:
            on_cells(cells)
        for j, cell in enumerate(cells):
            y = cell.endpoint()
            side = iso.sign(y[0])
            if waiting and (cell.box()[0] * waiting - sl).lo <= 0:
                waiting = 0
            if side and (y[0] * side - sl).lo > 0 and y[1].lo > 0:
                if (y[2] * side).lo > 0:
                    waiting = side
                if waiting == side and (y[2] * side).hi < 0:
                    segments += 1
                    waiting = 0
            if minimum is None and y[3].lo > 0:
                minimum, when = _turn(cell, rounds)
            if minimum is not None and y[3].lower > cutoff:
                test = exterior(a, y, horizon)
                if test is not None:
                    return Reading(begin + j + 1, minimum, when, segments, test)
            if (y[-1] - horizon).lo > 0:
                raise UnverifiedStep("Observation before the requested test")
    raise UnverifiedStep("Escape test unresolved in the specified budget")

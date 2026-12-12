"""Certify all strict near minima without a grid-boundary exclusion.

Adjacent increasing panels are combined before asking for endpoint signs.
A binary is an ordinary positive-slope minimum in the regularized time.
Events of different pairs may be simultaneous. See research/encounter_count.md.
"""

from __future__ import annotations

from bisect import bisect_left
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import zip_longest
from types import SimpleNamespace

from . import global_events as ge
from . import global_flow as gf
from .closed_window import _bernstein, _gap, _product, _trim
from .series_cells import SeriesCell
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


@dataclass(frozen=True)
class Hit:
    pair: tuple[int, int]
    time: I
    distance: I
    bracket: tuple[F, F]


@dataclass(frozen=True)
class _Jet:
    """Dyadic polynomial, error in the norm sum (k+1)|coefficient k|."""

    p: tuple
    r: int
    b: int

    def norm(self):
        return sum(k * abs(x) for k, x in enumerate(self.p, 1))

    def __neg__(self):
        return _Jet(tuple(-x for x in self.p), self.r, self.b)

    def __add__(self, y):
        if isinstance(y, int):
            y = _Jet((y << self.b,), 0, self.b)
        return _Jet(
            tuple(a + b for a, b in zip_longest(self.p, y.p, fillvalue=0)),
            self.r + y.r,
            self.b,
        )

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        if isinstance(y, int):
            return _Jet(tuple(y * x for x in self.p), abs(y) * self.r, self.b)
        u = self.norm() * y.r + (y.norm() + y.r) * self.r
        row = tuple(x >> self.b for x in _product(self.p, y.p))
        return _Jet(row, -((-u) >> self.b) + len(row) * (len(row) + 1) // 2, self.b)

    __rmul__ = __mul__


@dataclass(frozen=True)
class _Band:
    poly: tuple
    radius: int
    scale: int

    def at(self, left, right):
        a, d = _bernstein(self.poly, left, right)
        return F(min(a) - self.radius * d, d * self.scale), F(
            max(a) + self.radius * d, d * self.scale
        )


def _bands(data, step, i):
    """May only use the analytic derivative error for SeriesCell."""
    if not isinstance(step, SeriesCell):
        raise TypeError("Analytic head and tail required")
    b = step.bits
    one = 1 << b
    k = len(step.coefficients[0]) - 1

    def constant(c):
        v = (c.hi + c.lo) // 2
        return _Jet((v,), c.hi - v, b)

    coeff = tuple(map(constant, data.coeff))
    y = tuple(
        _Jet(p, (k + 2) * r, b)
        for p, r in zip(step.coefficients, step.radii, strict=True)
    )
    g = ge.radial(SimpleNamespace(coeff=coeff), y, i)
    row = list(g.p)
    e = g.r
    drop = 0
    while len(row) > 1 and drop + len(row) * abs(row[-1]) <= max(e, one >> k):
        drop += len(row) * abs(row.pop())
    der = tuple(j * x for j, x in enumerate(row[1:], 1)) or (0,)
    gap, err = _gap(step, i)
    err += _trim(gap, max(err, one**4 >> k))
    return (
        _Band(step.coefficients[-1], step.radii[-1], one),
        _Band(tuple(gap), err, one**4),
        _Band(tuple(row), e + drop, one),
        _Band(der, e + drop, one),
    )


def _test_bands(bands, h, left, right, H, cut):
    t, r, g, d = (a.at(left, right) for a in bands)
    tiny = F(1, bands[0].scale)
    if t[0] >= H + tiny or r[0] >= cut + tiny or d[1] <= -tiny:
        return ("skip", 0)
    if g[0] >= tiny:
        return ("+", 0)
    if g[1] <= -tiny:
        return ("-", 0)
    if d[0] >= tiny and t[0] >= tiny and t[1] <= H - tiny and r[1] <= cut - tiny:
        return ("up", d[0] / h)
    return None


def _simple(data, step, i, a, b, H, cut):
    y = step.box(a, b)
    t = y[-1]
    if t.lower > H:
        return ("skip", 0)
    r = ge.distance(y, i)
    if r.lower > cut:
        return ("skip", 0)
    v = ge.radial(data, y, i)
    if v.lo > 0:
        return ("+", 0)
    if v.hi < 0:
        return ("-", 0)
    d = ge.radial(data, y, i, slope=True)
    if d.hi < 0:
        return ("skip", 0)
    if d.lo > 0 and t.lo > 0 and t.upper < H and r.upper < cut:
        return ("up", d.lower)
    return None


@dataclass(frozen=True)
class _Panel:
    step: object
    start: F
    left: F
    right: F
    slope: F

    def box(self, a, b):
        return self.step.box(
            (a - self.start) / self.step.width, (b - self.start) / self.step.width
        )


def _cover(data, steps, i, H, cut, stats):
    s = F(0)
    for step in steps:
        pure = isinstance(step, SeriesCell)
        depth = len(step.coefficients[0]) - 1 if pure else 32
        cap = 128 * (depth + 1) ** 2 if pure else 4096
        bands = None
        stack = [(F(0), F(1), 0)]
        while stack:
            a, b, n = stack.pop()
            cap -= 1
            stats[0] += 1
            if cap < 0:
                raise UnverifiedStep("Radial cover exhausted its subdivision budget")
            status = _simple(data, step, i, a, b, H, cut)
            if status is None and pure and n >= 4:
                if bands is None:
                    bands = _bands(data, step, i)
                stats[1] += 1
                status = _test_bands(bands, step.width, a, b, H, cut)
            if status is None:
                if n == depth:
                    raise UnverifiedStep("Unresolved derivative, endpoint or cutoff")
                mid = (a + b) / 2
                stack.extend(((mid, b, n + 1), (a, mid, n + 1)))
            else:
                flag, m = status
                yield (
                    flag,
                    (
                        _Panel(step, s, s + a * step.width, s + b * step.width, m)
                        if flag == "up"
                        else None
                    ),
                )
        s += step.width


def _root(data, panels, i, stats):
    a, b = panels[0].left, panels[-1].right
    m = min(p.slope for p in panels)
    rights = [p.right for p in panels]
    left, right = a, b
    cache = {}

    def read(x):
        if x not in cache:
            panel = panels[bisect_left(rights, x)]
            cache[x] = ge.radial(data, panel.box(x, x), i)
            stats[2] += 1
        return cache[x]

    for upper in (False, True):
        lo, hi = left, right
        for _ in range(data.bits // 2):
            x = (lo + hi) / 2
            v = read(x)
            if v.lo <= 0 <= v.hi:
                # Optional tightening. A poor global slope bound cannot
                # defeat the two independent one-sided searches.
                h = max(-v.lower, v.upper) / m
                a, b = max(a, x - h), min(b, x + h)
            if v.lo <= 0 if upper else v.hi < 0:
                lo = x
            else:
                hi = x
        if upper:
            b = min(b, hi)
        else:
            a = max(a, lo)
    boxes = [
        p.box(max(p.left, a), min(p.right, b))
        for p in panels
        if p.left <= b and a <= p.right
    ]

    def hull(z):
        return I(min(x.lo for x in z), max(x.hi for x in z), data.bits)

    return Hit(
        tuple(sorted(gf.EDGES[i])),
        hull([y[-1] for y in boxes]),
        hull([ge.distance(y, i) for y in boxes]),
        (a, b),
    )


def minima(data, steps, horizon, cutoff):
    """Trusted input is a continuous forward chain enclosing t=0 through t>H.

    Return hits sorted for display by lower time bound and a statistics tuple
    (interval tests, polynomial tests, root probes). The order of overlapping
    time intervals from different pairs is left undetermined.
    """
    H, c = _rational(horizon), _rational(cutoff)
    if (
        min(H, c) <= 0
        or not steps
        or any(s.width <= 0 or s.bits != data.bits for s in steps)
    ):
        raise ValueError(
            "Positive horizon, cutoff and compatible forward cells required"
        )
    if not steps[0].clock(0).contains(0) or steps[-1].clock(1).lower <= H:
        raise UnverifiedStep("Insufficient clock range")
    hits = []
    stats = [0, 0, 0]
    for i in range(3):
        prev = "skip"
        group = []
        for state, panel in _cover(data, steps, i, H, c, stats):
            if state == "up":
                group.append(panel)
                continue
            if group:
                if prev == "skip" or state == "skip" or (prev == "+" and state == "-"):
                    raise UnverifiedStep(
                        "Inconsistent certificates at a panel boundary"
                    )
                if prev == "-" and state == "+":
                    hits.append(_root(data, group, i, stats))
                group = []
            prev = state
        if group:
            raise UnverifiedStep("Incomplete bracket")
    hits.sort(key=lambda x: (x.time.lower, x.pair, x.bracket[0]))
    return tuple(hits), tuple(stats)

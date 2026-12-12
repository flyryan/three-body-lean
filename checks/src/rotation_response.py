"""Signed variation of the spatial orientation at an equilateral to Euler passage."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from functools import cached_property, lru_cache

from . import lineup as lu
from . import pole_series as ps
from . import word_boxes as wb
from . import zero_spin as zs
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep

CENTER = F(".05146368965164890923392683747620289934863768675280278932027378853014172")
SLOPE = F("-1028.316523498921186488329234038904765464410079506638699")
EPS = F(1, 32768)


def basis(bits):
    a = I.point(2, bits).sqrt()
    b = I.point(F(3, 2), bits).sqrt()
    return ((a, 0), (a / 2, b), (-a / 2, b))


def project(x, B):
    return tuple((x[0] * p + x[2] * q, x[1] * p + x[3] * q) for p, q in B)


def rhs(x, bits, modifier):
    B = basis(bits)
    y, p, v, d = x[:4], x[4:8], x[8], x[9:12]
    e = (lu.dot(y, y) - 1) if modifier else 0
    dy = tuple(h - (v + e) * q for q, h in zip(y, p))
    dp = [(v * h - e * q) * F(1, 2) for q, h in zip(y, p)]
    dd = []
    for (r, b), a, z, t in zip(B, project(y, B), project(dy, B), d, strict=True):
        d3 = t * t * t
        dd.append(-d3 * lu.dot(a, z))
        for i in (0, 1):
            t1 = a[i] * d3 * F(1, 6)
            dp[i] -= t1 * r
            dp[i + 2] -= t1 * b
    dv = sum(d) * F(1, 6) - v * v * F(1, 2) + e * F(1, 2)
    return (*dy, *dp, dv, *dd)


def graph(bits, modifier=False):
    g = lu._Graph(bits)
    x = tuple(g.node("input", i) for i in range(12 if modifier else 13))
    t = rhs(x, bits, modifier)
    if not modifier:
        t = t + (x[12] * 0,)
    return tuple(g.nodes), tuple(k.index for k in t)


@dataclass(frozen=True)
class Dynamics:
    bits: int

    @cached_property
    def graph(self):
        return graph(self.bits)

    flow = lu.Equations.flow


@dataclass(frozen=True)
class Seed:
    bits: int

    def graph(self):
        return graph(self.bits, True)


def data(bits):
    zero = I.point(0, bits)
    one = zero + 1
    k = (1 + (one * 13).sqrt()) / 4
    rt = (one * 2).sqrt()
    y = (rt / 2, zero, zero, rt / 2)
    origin = y + tuple(-x for x in y) + (-one, one, one, one)

    def col(x, y):
        Y = tuple(rt * h / 4 for h in (x, y, y, -x))
        u = (x, y)
        D = tuple(-lu.dot(u, r) / 2 for r in zs.Face(bits).model.data.beta)
        return Y + tuple(t * (k - 1) for t in Y) + (zero,) + D

    Y = (zero, rt, -rt, zero)
    rot = Y + tuple(-t / 2 for t in Y) + (zero,) * 4
    return (k, k, one / 2), (origin, col(one, zero), col(zero, one), rot)


@lru_cache(maxsize=4)
def chart(bits=384, n=31):
    s = Seed(bits)
    rt, start = data(bits)
    print("Computing incoming graph", bits, n, flush=True)
    idx = ps.indices(n)
    co = ps.coefficients(s, n, rt, start)
    radius = F(1, 32)
    small = F(1, 1000)
    bound, _ = ps.majorant(s, start[0], ps._variation(idx, co, radius))
    _, lip = ps.majorant(s, start[0], (small,) * 12)
    decay = F(n + 1, 2)
    print("Bounds", float(bound), float(lip), float(decay), flush=True)
    if decay <= lip:
        raise UnverifiedStep("Initial decay too small")
    return ps.Chart(
        s,
        n,
        rt,
        idx,
        co,
        radius,
        I.point(bound, 80).upper,
        I.point(lip, 80).upper,
        decay,
        small,
    )


def initial(seed, c, slope, d, h):
    bits = seed.system.bits
    scale = d + (abs(slope) + 1 / EPS) * h
    if abs(c) + scale >= 1:
        raise ValueError("Seed outside amplitudes")
    x = I.point(c, bits)
    powers = [I.point(1, bits)]
    for _ in range(seed.order):
        powers.append(powers[-1] * x)
    V = [I.point(0, bits)] * 12
    A = list(V)
    B = list(V)
    err = [seed.tail(EPS)] * 12
    for (i, j, l), row in zip(seed.powers, seed.coeff, strict=True):
        n = i + j + l
        e = EPS**n
        p = e * powers[j] if l == 0 else None
        q = (j * e) * powers[j - 1] if l == 0 and j > 0 else None
        r = powers[j] * (e / EPS) if l == 1 else None
        E = F(n * (n - 1), 2) * scale**2 * e
        for m, a in enumerate(row):
            if p is not None:
                V[m] += p * a
            if q is not None:
                A[m] += q * a
            if r is not None:
                B[m] += r * a
            err[m] += ps.abs_upper(a) * E
    z = I.point(0, bits)
    elts = tuple(
        wb.Ball(p, (q * d, (r + q * slope) * h), e)
        for p, q, r, e in zip(V, A, B, err, strict=True)
    )
    zero = wb.Ball(z, (z, z), F(0))
    return wb.unpack(elts + (zero,))


def physical(y):
    x, p = y[:4], y[4:8]

    def shape(X, Y):
        a, b, c, d = X
        e, f, g, h = Y
        return (
            a * e + b * f - c * g - d * h,
            a * g + b * h + c * e + d * f,
            a * h - b * g + c * (-f) + d * e,
        )

    n = shape(x, x)
    v = y[8]
    w = tuple(2 * (a - b * v) for a, b in zip(shape(x, p), n))
    spin = x[0] * p[1] - x[1] * p[0] + x[2] * p[3] - x[3] * p[2]
    return (*n, *w, spin)


def run(
    bits=384,
    seed_order=30,
    order=78,
    parts=40,
    factor=F(2, 3),
    d=F("3e-45"),
    h=F("1e-45"),
    c=CENTER,
    slope=SLOPE,
    display=False,
):
    s = Dynamics(bits)
    seed = chart(bits, seed_order)
    init, err = initial(seed, c, slope, d, h)
    f = 1 << bits
    if display:
        print("initial err", max(err) / f, "tail", float(seed.tail(EPS)), flush=True)
    count = 0
    for end, T, step in zs.grid(F(44), factor):
        init, boxes, err = s.flow(
            T, step, order, init, err, parts, guard=6, transport=True
        )
        count += len(boxes)
        if not all(
            0 < r[2 * i] - r[2 * i + 1] and r[2 * i] + r[2 * i + 1] < 46 * f
            for r in boxes
            for i in (9, 10, 11)
        ):
            raise UnverifiedStep("Unresolved reciprocal lengths")
        if display:
            print(
                float(end),
                len(boxes),
                max(err) / f,
                "scaled",
                max(err) / f / float(h),
                tuple(max(abs(t) for t in row) / f for row in init[1:]),
                flush=True,
            )
    print("Physical cells", count, flush=True)
    X, L, U = [wb.pt(tuple(F(t, f) for t in row), bits) for row in init]
    out = tuple(
        wb.Ball(x, (l, u), F(r, f)) for x, l, u, r in zip(X, L, U, err, strict=True)
    )
    y = physical(out)
    g, om, a, b = zs.rates(bits)
    k = zs.frame(bits)
    w = -y[0] * k - y[1] / 2
    p = -y[3] * k - y[4] / 2
    state = (
        (p + w * b) * (a + b).reciprocal(),
        (w * a - p) * (a + b).reciprocal(),
        y[2],
        (y[5] + y[2] * g) * om.reciprocal(),
        y[6],
    )
    angle = sum(out[i] * X[i - 1] - out[i - 1] * X[i] for i in (1, 3))
    if display:
        for x in (*state, angle):
            print(
                "row",
                float(lu.mid(x.value)),
                float(lu.mid(x.linear[0]) / d),
                float(lu.mid(x.linear[1]) / h),
                float(x.err / h),
                flush=True,
            )
    return state, angle, out


def row_bounds(bits=160):
    g, om, a, b = zs.rates(bits)
    u, m, z, d, j = tuple(
        zs.Diff(I.bounds(-zs.RAD, zs.RAD, bits), wb.pt(lu.unit(i, 5), bits))
        for i in range(5)
    )
    y = u + m
    p = u * a - m * b
    w = d * om - z * g
    x = (1 - y * y - z * z).sqrt()
    dx = -(p * y + w * z) / x
    speed = dx * dx + p * p + w * w
    r = zs.frame(bits)
    gap = (
        (x + 1).sqrt().inv(),
        (1 - x / 2 + y * r).sqrt().inv(),
        (1 - x / 2 - y * r).sqrt().inv(),
    )
    cub = tuple(t * t * t for t in gap)
    v = (sum(gap) / 3 - speed / 4 - j * j).sqrt()
    gx = ((cub[1] + cub[2]) / 2 - cub[0]) / 3
    gy = (cub[2] - cub[1]) * r / 3
    f = gx * x + gy * y + speed
    Y = gy - y * f - p * v / 2 - 2 * j * (z * dx - x * w)
    Z = -z * f - w * v / 2 - 2 * j * (x * p - y * dx)
    rows = (
        (Y + p * b) / (a + b) - u * a,
        (p * a - Y) / (a + b) + m * b,
        (Z + w * g) / om + z * om + d * g,
        j * (-v / 2 + 2 * g),
    )
    return tuple(sum(map(wb.mag, x.grad)) for x in rows), tuple(
        y.lower for y in (a, b, g, 2 * g)
    )


def prove(state, angle, out, d=F("3e-45"), h=F("1e-45")):
    """Check transversality and bound the full asymptotic phase derivative."""

    def require(ok, why):
        if not ok:
            raise UnverifiedStep(why)

    rows, rates = row_bounds()
    require(
        all(
            x < F(11, 100) * v and x < F(21, 100) * (v - F(1, 8))
            for x, v in zip(rows, rates, strict=True)
        ),
        "Rotating graph bounds",
    )
    require(d > 0 and h > 0, "Invalid parameter widths")

    def m(tag):
        return wb.mag(tag)

    def size(row):
        return m(row.value) + m(row.linear[0]) / 2 + row.err

    def dc(row):
        return (m(row.linear[0]) + 2 * row.err) / d

    def db(row):
        return (m(row.linear[1]) + row.err) / h

    def stable(test):
        _, v, z, D, j = state
        return max(test(v), test(z) + test(D), test(j))

    u, v, z, D, j = state
    require(stable(size) < zs.RAD / 2, "End state outside the graph")
    p = physical(out)
    x = p[1] * zs.frame(p[0].value.bits) - p[0] / 2
    require(
        x.value.lower - x.rad > F(".99") and out[8].value.lower - out[8].rad > 1,
        "Wrong chart",
    )
    # For mu=0 the stable motion with m=0 remains isosceles.
    margin = -u.linear[0].upper / 2 - m(u.value) - u.err - size(v) / 8
    slope = (-u.linear[0].upper - 2 * u.err) / d - stable(dc) / 8
    require(margin > F("3e-26") and slope > 3 * 10**19, "Unresolved root")
    delta = (db(u) + stable(db) / 8) / slope
    S = stable(db) + stable(dc) * delta
    require(delta < F("1e-19") and S < 2, "Loss of parameter precision")
    # The observed infinitesimal rotation uses the true Y in its first slot.
    correction = sum(t.rad for t in out[:4]) * sum(
        db(t) + dc(t) * delta for t in out[:4]
    )
    center = angle.linear[1] / h
    cost = angle.err / h + dc(angle) * delta + correction
    # Time integral of |delta b| + |w| |delta n|/2.
    tail = 8 * F(101, 100) * S / F(79, 100)
    require(
        center.lower - cost > -27349 and center.upper + cost < -27348 and tail < 21,
        "Unresolved angular response",
    )
    return (
        margin,
        slope,
        delta,
        S,
        center.lower - cost - tail,
        center.upper + cost + tail,
    )

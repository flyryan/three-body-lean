"""A zero-spin connection from the negative equilateral equilibrium.

The equations on the invariant face are the zero-radius specialization
of the signed Jacobi sphere equations. Numeric proposals have no proof role.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache

from . import lineup as lu
from . import pole_series as ps
from . import word_boxes as wb
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


@dataclass(frozen=True)
class Face:
    bits: int

    @property
    def model(self):
        return lu.model((1, 1, 1), F(0), self.bits)

    def graph(self):
        g = lu._Graph(self.bits)
        y = tuple(g.node("input", i) for i in range(12))
        t = self.model.rhs(y[:7] + (y[10] * 0,) * 2 + y[7:10] + (y[11] * 0,))
        z = t[:7] + t[9:12] + (y[10] * 0, y[11] * 0)
        return tuple(g.nodes), tuple(x.index for x in z)


@lru_cache(maxsize=4)
def incoming(bits=300, order=19):
    s = Face(bits)
    origin = wb.pt((0, 0, 1, 0, 0, 0, -1, 1, 1, 1, 0, 0), bits)
    zero = origin[0]
    rate = (1 + I.point(13, bits).sqrt()) / 4

    def mode(i):
        a, b = wb.pt(lu.unit(i, 2) if i < 2 else (0, 0), bits)
        beta = s.model.data.beta
        return (
            a,
            b,
            zero,
            a * rate,
            b * rate,
            zero,
            zero,
            *(-lu.dot((a, b), q) / 2 for q in beta),
            zero,
            zero,
        )

    starts = (origin, mode(0), mode(1), mode(2))
    idx = ps.indices(order)
    coeff = ps.coefficients(s, order, (rate,) * 3, starts)
    radius = F(1, 32)
    small = F(1, 1000)
    bound, _ = ps.majorant(s, origin, ps._variation(idx, coeff, radius))
    _, lip = ps.majorant(s, origin, (small,) * 12)
    decay = (order + 1) * rate.lower
    if decay <= lip:
        raise UnverifiedStep("Decay for initial series")
    return ps.Chart(
        s,
        order,
        (rate,) * 3,
        idx,
        coeff,
        radius,
        I.point(bound, 64).upper,
        I.point(lip, 64).upper,
        decay,
        small,
    )


EPS = F(1, 32768)


def initial(chart, c, w):
    """Parameter u with |u|<=1, second amplitude EPS*(c+w*u)."""
    if abs(c) + abs(w) > 1:
        raise ValueError("Direction out of bounds")
    bits = chart.system.bits
    tail = chart.tail(EPS)
    V = [I.point(0, bits)] * 10
    D = list(V)
    E = [tail] * 10
    p = I.point(c, bits)
    y = [I.point(1, bits)]
    for _ in range(chart.order):
        y.append(y[-1] * p)
    for (a, b, k), row in zip(chart.powers, chart.coeff, strict=True):
        if k:
            continue
        d = EPS ** (a + b)
        h = y[b] * d
        j = y[b - 1] * (b * w * d) if b else I.point(0, bits)
        e = abs(w) ** 2 * (b * (b - 1) // 2) * d
        for i, q in enumerate(row[:10]):
            V[i] += h * q
            D[i] += j * q
            E[i] += e * ps.abs_upper(q)
    Z = I.point(0, bits)
    data = tuple(wb.Ball(v, (d,), e) for v, d, e in zip(V, D, E))
    zero = wb.Ball(Z, (Z,), F(0))
    return wb.unpack(data[:7] + (zero, zero) + data[7:] + (zero,))


# Endpoints in units of 1/1000. Column 2 gives an upper step bound by reciprocal.
PREFIX = (
    (8200, 5),
    (10600, 25),
    (11000, 40),
    (11200, 90),
    (11270, 230),
    (11300, 650),
    (11307, 1500),
    (11324, 3100),
    (11333, 1500),
    (11357, 650),
    (11440, 250),
    (11630, 100),
    (12000, 45),
    (13700, 28),
    (17000, 13),
)


def grid(T=F(44), factor=F(1)):
    prev = F(0)
    for x, n in (*PREFIX, (1000 * T, 9)):
        t = F(x, 1000)
        if t <= prev:
            raise ValueError("Nonincreasing cuts")
        yield t, t - prev, F(1, n) * factor
        prev = t


def frame(bits):
    return I.point(3, bits).sqrt() / 2


def tangent(row, bits):
    return (-frame(bits) * row[0] - row[1] / 2, -frame(bits) * row[3] - row[4] / 2)


def nominal(c, T, *, order=28, factor=F(1), bits=260, seed_order=17, display=False):
    chart = incoming(bits, seed_order)
    # No error radius needed for an untrusted estimate of the derivative.
    init, _ = initial(chart, c, F(1, 2))
    for end, length, h in grid(T, factor):
        init = chart.system.model.flow(length, h, order, init)[0]
        if display:
            print(
                float(end),
                [round(x / (1 << bits), 6) for x in init[0][:7]],
                max(abs(x) / (1 << bits) for x in init[0]),
            )

    def data(row):
        y = tuple(F(x, 1 << bits) for x in row)
        a, b = tangent(y, bits)
        return y, lu.mid(a), lu.mid(b)

    return tuple(map(data, init))


def find(c=F(".0514647515"), stages=(19, 22, 26, 32, 39, 44), **options):
    for T in stages:
        for _ in range(6):
            (y, x, u), (_, d, g) = nominal(c, F(T), **options)
            change = (x + F(47, 100) * u) / (2 * (d + F(47, 100) * g))
            print(
                T,
                "height",
                float(y[2]),
                "tangent",
                float(x),
                float(u),
                "deriv",
                float(2 * d),
                "shift",
                float(change),
                flush=True,
            )
            c = lu.round_dyadic(c - change, 160)
            print("center", str(c), flush=True)
            if abs(x + F(47, 100) * u) < F("1e-8"):
                break
    return c


CENTER = F(75214266688974325681907887150181815223743184681, 2**160)


def integrate(
    c=CENTER,
    w=F("5e-25"),
    T=44,
    *,
    order=38,
    parts=18,
    factor=F(1),
    bits=288,
    seed_order=19,
    display=False,
):
    chart = incoming(bits, seed_order)
    s = chart.system.model
    init, error = initial(chart, c, w)
    boxes = []
    f = 1 << bits
    for end, length, h in grid(T, factor):
        if display:
            print("to", float(end), flush=True)
        init, b, error = s.flow(
            length, h, order, init, error, parts, guard=7, transport=True
        )
        boxes.extend(
            tuple(I(x - y, x + y, bits) for x, y in zip(r[::2], r[1::2])) for r in b
        )
        if display:
            print(
                len(b),
                [round(y / f, 5) for y in init[0][:7]],
                float(max(map(abs, init[1])) / f),
                max(error) / f,
                flush=True,
            )
    return init, error, boxes


@dataclass(frozen=True)
class Diff:
    value: I
    grad: tuple

    def promote(self, y):
        if isinstance(y, Diff):
            return y
        b = self.value.bits
        return Diff(
            y if isinstance(y, I) else I.point(y, b), (I.point(0, b),) * len(self.grad)
        )

    def __neg__(self):
        return Diff(-self.value, tuple(-z for z in self.grad))

    def __add__(self, q):
        y = self.promote(q)
        return Diff(
            self.value + y.value,
            tuple(a + b for a, b in zip(self.grad, y.grad, strict=True)),
        )

    __radd__ = __add__

    def __sub__(self, q):
        return self + -self.promote(q)

    def __rsub__(self, q):
        return -self + q

    def __mul__(self, q):
        y = self.promote(q)
        return Diff(
            self.value * y.value,
            tuple(
                a * y.value + b * self.value
                for a, b in zip(self.grad, y.grad, strict=True)
            ),
        )

    __rmul__ = __mul__

    def __truediv__(self, y):
        if isinstance(y, Diff):
            return self * y.inv()
        if isinstance(y, I):
            return self * y.reciprocal()
        return self * F(1, y)

    def sqrt(self):
        y = self.value.sqrt()
        return Diff(y, tuple(d * y.reciprocal() / 2 for d in self.grad))

    def inv(self):
        y = self.value.reciprocal()
        return Diff(y, tuple(-d * y.square() for d in self.grad))


def rates(bits):
    rt = I.point(2, bits).sqrt()
    mu = rt * F(7, 12)
    c = rt * F(29, 12)
    g = (rt * F(5, 6)).sqrt() / 4
    om = (mu - g.square()).sqrt()
    t = (c + g.square()).sqrt()
    return g, om, t - g, t + g


RAD = F(1, 800)


def stable_test(bits=128):
    g, om, a, b = rates(bits)
    u, m, z, d = tuple(
        Diff(I.bounds(-RAD, RAD, bits), wb.pt(lu.unit(i, 4), bits)) for i in range(4)
    )
    y = u + m
    p = u * a - m * b
    w = d * om - z * g
    n = (1 - y * y - z * z).sqrt()
    h = -(p * y + w * z) / n
    speed = h * h + p * p + w * w
    r = frame(bits)
    gap = (
        (n + 1).sqrt().inv(),
        (1 - n / 2 + y * r).sqrt().inv(),
        (1 - n / 2 - y * r).sqrt().inv(),
    )
    cub = tuple(t * t * t for t in gap)
    v = (sum(gap) / 3 - speed / 4).sqrt()
    gx = ((cub[1] + cub[2]) / 2 - cub[0]) / 3
    gy = (cub[2] - cub[1]) * r / 3
    f = gx * n + gy * y + speed
    Y = gy - y * f - p * v / 2
    Z = -z * f - w * v / 2
    # Nonlinear remainders in diagonal (real and rotating) coordinates.
    du = (Y + p * b) / (a + b) - u * a
    dm = (p * a - Y) / (a + b) + m * b
    dd = (Z + w * g) / om + z * om + d * g

    def rowsum(row):
        return sum(wb.mag(x) for x in row.grad)

    return (g, om, a, b), tuple(map(rowsum, (du, dm, dd)))


def isosceles_test(bits=128, count=128):
    """Transverse coefficient on Q to A for x=cos(2 theta)."""
    rt = I.point(2, bits).sqrt()

    def bound(j):
        x = I.bounds(F(j, count), F(j + 1, count), bits)
        d = (2 - x).sqrt().reciprocal()
        b = (1 + x).sqrt().reciprocal()
        V = (b + 2 * rt * d) / 6
        Vx = (-b * b * b / 2 + rt * d * d * d) / 6
        Vbb = rt * d * d * d * d * d * F(3, 4)
        return (4 * (Vbb - x * Vx - 2 * V + 1)).lower

    return min(map(bound, range(count)))


def section_data(row, bits):
    g, om, a, b = rates(bits)
    y, p = tangent(row, bits)
    return (
        (p + b * y) * (a + b).reciprocal(),
        (a * y - p) * (a + b).reciprocal(),
        row[2],
        (row[5] + row[2] * g) * om.reciprocal(),
    )


def tail_rows(init, error, bits):
    c, t = init

    def point(row):
        return wb.pt(tuple(F(x, 1 << bits) for x in row), bits)

    box = tuple(I(-q, q, bits) for q in error)
    return tuple(
        zip(
            *(section_data(row, bits) for row in [point(c), point(t), box]), strict=True
        )
    )


def syzygies(boxes):
    """Enclose every contact using a whole cell on each side."""
    groups = []
    for i, h in enumerate(boxes):
        if h[2].lo <= 0 <= h[2].hi:
            if groups and i == groups[-1][-1] + 1:
                groups[-1].append(i)
            else:
                groups.append([i])
    reports = []
    for idx in groups:
        if idx[0] == 0 or idx[-1] + 1 == len(boxes):
            raise UnverifiedStep("Need bracketing cells")
        a = boxes[idx[0] - 1][2]
        b = boxes[idx[-1] + 1][2]
        if (a * b).hi >= 0:
            raise UnverifiedStep("Unresolved contact")
        s = 1 if a.hi < 0 else -1
        speed = min((s * boxes[i][5]).lower for i in idx)
        if speed <= 0:
            raise UnverifiedStep("Contact derivative")
        possible = [
            3 - j
            for j in range(3)
            if all(
                boxes[i][9 + j].hi < boxes[i][9 + k].lo
                for i in idx
                for k in range(3)
                if k != j
            )
        ]
        if len(possible) != 1:
            raise UnverifiedStep("Unresolved middle")
        reports.append((possible[0], idx, speed))
    return reports


@dataclass(frozen=True)
class Crossing:
    directions: tuple
    code: str
    count: int
    min_gap: F
    contact_speeds: tuple
    shooting: tuple
    contraction: F
    orientation: F


def test_tail(rows, local):
    """Check a transverse graph intersection on |parameter|<=1/2.

    Each triple encloses a real affine function plus an analytic error on
    the unit disk. Use a norm on R x R x C. For the focus, l1 is a safe
    upper bound on its Euclidean norm.
    """
    (g, om, a, b), lip = local
    q = max(lip[0] / a.lower, lip[1] / b.lower, lip[2] / g.lower)
    if q >= F(1, 8) or min(g.lo, om.lo, a.lo, b.lo) <= 0:
        raise UnverifiedStep("Stable graph contraction")

    def size(row):
        c, d, e = row
        return wb.mag(c) + wb.mag(d) / 2 + wb.mag(e)

    def slope(row):
        _, d, e = row
        return wb.mag(d) + 2 * wb.mag(e)

    u, m, z, d = rows
    height = max(size(m), size(z) + size(d))
    if height >= RAD / 2:
        raise UnverifiedStep("Outside the stable graph")
    # On m=0 the graph has u=0 by isosceles symmetry. The same
    # q/(1-q) Lipschitz constant applies in the other directions.
    k = q / (1 - q)
    c, x, e = u
    jump = -x.upper / 2 - wb.mag(c) - wb.mag(e) - k * size(m)
    cross = -x.upper - 2 * wb.mag(e) - k * max(slope(m), slope(z) + slope(d))
    if min(jump, cross) <= 0:
        raise UnverifiedStep("No certified transverse crossing")
    return q, jump, cross


def certify(c=CENTER, w=F("5e-25"), *, mesh=0, display=False):
    c, w = map(_rational, (c, w))
    if not (w > 0 and abs(c) + w < 1):
        raise ValueError("Invalid direction chart")
    bits, order, parts, factor, seed_order = (
        (288, 38, 18, F(1), 19),
        (320, 46, 23, F(2, 3), 21),
    )[mesh]
    if isosceles_test(bits) <= F(7, 10):
        raise UnverifiedStep("Meridian direction")
    init, error, hulls = integrate(
        c,
        w,
        44,
        order=order,
        parts=parts,
        factor=factor,
        bits=bits,
        seed_order=seed_order,
        display=display,
    )
    end = hulls[-1]
    if (end[1] * frame(bits) - end[0] / 2).lo <= 0 or end[6].lo <= 0:
        raise UnverifiedStep("Wrong Euler chart")
    if min(x.lo for h in hulls for x in h[9:12]) <= 0:
        raise UnverifiedStep("Positive reciprocal distances")
    gap = 1 / max(x.upper for h in hulls for x in h[9:12])
    hits = syzygies(hulls)
    code = "".join(str(label) for label, _, _ in hits)
    if code != "3213" + "2" * 7:
        raise UnverifiedStep("Wrong crossing history")
    rows = tail_rows(init, error, bits)
    q, jump, cross = test_tail(rows, stable_test(bits))
    return Crossing(
        (c - w / 2, c + w / 2),
        code,
        len(hulls),
        gap,
        tuple(r[-1] for r in hits),
        rows,
        q,
        cross,
    )

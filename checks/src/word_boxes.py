"""Two neighboring letters through one radial turn. All proposed centers
are untrusted. See word_clearance.md for the actual checks.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product

from . import lineup as lu
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep


def matvec(A, x):
    return lu.matvec(A, x)


def transpose(M):
    return tuple(zip(*M, strict=True))


def mm(A, B):
    return transpose(tuple(matvec(A, x) for x in transpose(B)))


def turn(x):
    return lu.flip(x)


def pt(z, bits):
    return tuple(I.point(x, bits) for x in z)


def ulps(z):
    return tuple(map(lu.point_ulp, z))


def dyadic(x, bits=105):
    return tuple(lu.round_dyadic(t, bits) for t in x)


def mag(x):
    return F(max(-x.lo, x.hi), 1 << x.bits)


@dataclass(frozen=True)
class Ball:
    value: I
    linear: tuple
    err: F

    def __post_init__(self):
        if self.err < 0:
            raise ValueError("Negative radius")
        object.__setattr__(self, "err", I.point(self.err, self.value.bits).upper)

    @property
    def rad(self):
        return self.err + sum(map(mag, self.linear))

    def promote(self, b):
        if isinstance(b, Ball):
            return b
        bits = self.value.bits
        if not isinstance(b, I):
            b = I.point(b, bits)
        return Ball(b, (I.point(0, bits),) * len(self.linear), F(0))

    def __add__(self, b):
        b = self.promote(b)
        return Ball(
            self.value + b.value,
            tuple(x + y for x, y in zip(self.linear, b.linear, strict=True)),
            self.err + b.err,
        )

    __radd__ = __add__

    def __neg__(self):
        return Ball(-self.value, tuple(-x for x in self.linear), self.err)

    def __sub__(self, b):
        return self + -self.promote(b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        b = self.promote(b)
        return Ball(
            self.value * b.value,
            tuple(
                x * b.value + y * self.value
                for x, y in zip(self.linear, b.linear, strict=True)
            ),
            mag(self.value) * b.err + mag(b.value) * self.err + self.rad * b.rad,
        )

    __rmul__ = __mul__

    def __truediv__(self, b):
        return self * F(1, b)

    def sqrt(self):
        m, d = self.value.lower, self.rad
        if d >= m:
            raise UnverifiedStep("Complex root branch")
        y = self.value.sqrt()
        h = d / (y.lower + I.point(m - d, y.bits).sqrt().lower)
        return Ball(
            y,
            tuple(x * y.reciprocal() / 2 for x in self.linear),
            (self.err + h * h) / (2 * y.lower),
        )

    def reciprocal(self):
        x = self.value
        m, d = max(x.lower, -x.upper), self.rad
        if d >= m:
            raise UnverifiedStep("Complex denominator")
        y = x.reciprocal()
        return Ball(
            y,
            tuple(-q * y.square() for q in self.linear),
            (self.err + d * d / (m - d)) / (m * m),
        )


def launch(s, sign, z, cols):
    """Ball arithmetic for the section coordinates, including six columns."""
    a, b, u, v = tuple(
        Ball(c, pt(row, s.bits), F(0))
        for c, row in zip(pt(z, s.bits), transpose(cols), strict=True)
    )
    shape1 = a + s.data.pole[0]
    shape2 = b + s.data.pole[1]
    shape3 = (1 - shape1 * shape1 - shape2 * shape2).sqrt()
    w = -(shape1 * u + shape2 * v) * shape3.reciprocal()
    D = tuple((1 + a * r[0] + b * r[1]).sqrt().reciprocal() for r in s.data.beta)
    f = 2 * lu.dot(D, s.k) - (u * u + v * v + w * w) * F(1, 4)
    beta = ((f + (f * f - 4 * s.spin**2).sqrt()) / 2).sqrt()
    zero = a.promote(0)
    return (
        shape1,
        shape2,
        shape3,
        u,
        v,
        w,
        zero,
        beta.reciprocal() * s.spin,
        beta * sign,
        *D,
        zero,
    )


def unpack(items):
    values = [tuple(x.value for x in items), *transpose([x.linear for x in items])]
    init = [ulps(row) for row in values]
    error = tuple(
        sum(q.hi - lu.point_ulp(q) for q in v) + I.point(x.err, x.value.bits).hi
        for x, v in zip(items, transpose(values), strict=True)
    )
    return init, error


def tangent(s, c, z):
    n, w = c[:3], c[3:6]
    a, b = c[7:9]
    h = n[2].reciprocal()
    dn = -lu.dot(n[:2], z[:2]) * h
    u = -h * (lu.dot(w[:2], z[:2]) + lu.dot(n[:2], z[2:]) + w[2] * dn)
    dD = tuple(
        -lu.dot(z[:2], r) * d * d * d / 2
        for d, r in zip(c[9:12], s.data.beta, strict=True)
    )
    dF = 2 * lu.dot(dD, s.k) - (lu.dot(w[:2], z[2:]) + w[2] * u) / 2
    db = dF * b * (b * b - a * a).reciprocal() / 2
    da = -db * a * b.reciprocal()
    zero = I.point(0, s.bits)
    return (*z[:2], dn, *z[2:], u, zero, da, db, *dD, zero)


def endpoint(x):
    return (x[2], x[6], x[0] * x[4] - x[1] * x[3])


def de(x, d):
    return (d[2], d[6], d[0] * x[4] + x[0] * d[4] - d[1] * x[3] - x[1] * d[3])


def nominal(s, sign, center, step, order):
    r, Y, J, ends = [], [], [], []
    for side in (0, 1):
        f = turn if side else tuple
        z = f(center[:4])
        c = s.initial(sign * (1 - 2 * side), pt(z, s.bits))
        init = [ulps(c)] + [
            ulps(tangent(s, c, pt(f(lu.unit(i, 4)), s.bits))) for i in range(4)
        ]
        result = s.flow(center[side + 4], step, order, init)[0]
        y, *d = [tuple(F(a, 1 << s.bits) for a in t) for t in result]
        dy = tuple(map(lu.mid, s.rhs(pt(y, s.bits))))
        zero = (F(0),) * len(y)
        d += [dy, zero] if side == 0 else [zero, dy]
        J += transpose(tuple(de(y, q) for q in d))
        r.extend(endpoint(y))
        Y.append(y)
        ends.append((y, tuple(d)))
    return Y, r, J, ends


def proposal(
    s, sign, current, previous, H, T, step=F(1, 4), order=20, guess=None, tol=F("1e-14")
):
    x = {3: (F("2.51"), 0), 2: (F("-1.255"), F("2.17")), 1: (F("-1.255"), -F("2.17"))}
    z = matvec(transpose((*H[sign], *map(turn, H[-sign]))), x[current] + x[previous])
    center = dyadic((*z, T + F(".107"), T + F(".107")) if guess is None else guess)
    for _ in range(13):
        Y, r, J, _ = nominal(s, sign, center, step, order)
        B = lu.inverse(J)
        if max(map(abs, r)) < tol:
            return center, tuple(dyadic(row) for row in B), Y
        delta = matvec(B, r)
        center = dyadic(tuple(t - r for t, r in zip(center, delta, strict=True)))
    raise UnverifiedStep("Proposal did not converge")


def base(s):
    n = s.spin.denominator.bit_length() - 1
    T = lu.round_dyadic(F("1.38629436111989061883446424") * (n + 2), 88)
    H = s.bases(T, F(1, 4), 22)
    return H, T


@dataclass(frozen=True)
class Map:
    sign: int
    label: int
    y: tuple
    dy: tuple
    err: tuple
    tube: tuple
    gap: F
    steps: int
    limits: tuple = ()


def evaluate(
    s, sign, middle, side, center, B, width, step=F(1, 6), order=30, parts=14, guard=8
):
    """Complex disc estimate near a rational proposal at a turn."""
    if side:
        sign = -sign
    f = turn if side else tuple
    z = f(center[:4])
    cols = [tuple(t * width for t in f(q[:4])) for q in transpose(B)]
    time = tuple(t * width for t in B[4 + side])
    if sign not in (-1, 1) or side not in (0, 1) or middle not in (1, 2, 3):
        raise ValueError("Invalid sign or letter")
    if width <= 0 or s.spin <= 0 or center[4 + side] <= sum(map(abs, time)):
        raise UnverifiedStep("Invalid width, spin or half duration")
    initial = launch(s, sign, z, cols)
    a0 = initial[7].value
    low = a0.lower - initial[7].rad
    high = a0.upper + initial[7].rad
    if not (0 < low < high < F(1, 2)):
        raise UnverifiedStep("Missing the small section")
    init, error = unpack(initial)

    def pm(x):
        return I.bounds(-x, x, s.bits)

    output, boxes, errors = s.flow(
        center[4 + side], step, order, init, error, parts, guard, transport=True
    )
    R = 1 << s.bits
    Y, *Q = [tuple(F(x, R) for x in row) for row in output]
    hulls = [
        tuple(I(q - r, q + r, s.bits) for q, r in zip(row[::2], row[1::2]))
        for row in boxes
    ]
    E = tuple(F(x, R) for x in errors)
    shifted = sum(map(abs, time))
    y = pt(Y, s.bits)
    pad = 3 * shifted
    radii = tuple(pad + sum(map(abs, row)) + t for row, t in zip(transpose(Q), E))
    deriv = s.terminal(y, radii, shifted)
    if any((abs(c) + r) * shifted >= pad for c, r in deriv):
        raise UnverifiedStep("Time shift too large")
    # Each new radius uses the previous one to bound the vector field
    # on the whole extended time segment. The first pass gives contraction.
    base = tuple(sum(map(abs, row)) + t for row, t in zip(transpose(Q), E))
    for _ in range(2):
        radii = tuple(
            I.point(u + shifted * (abs(c) + r), s.bits).upper
            for u, (c, r) in zip(base, deriv)
        )
        deriv = s.terminal(y, radii, shifted)
    tube = tuple(c + pm(r) for c, r in zip(y, radii))
    dy = tuple(
        tuple(q + t * c for q, (c, _) in zip(row, deriv)) for t, row in zip(time, Q)
    )
    err = tuple(t + shifted * d for t, (_, d) in zip(E, deriv))
    h0 = hulls + [tube]
    small = [i for i, h in enumerate(h0) if h[7].lower <= F(1, 2)]
    if (
        not small
        or small[-1] >= len(hulls)
        or any(h[6].lo <= 0 and s.rhs(h)[6].lo <= 0 for h in h0[: small[-1] + 1])
    ):
        raise UnverifiedStep("Small-radius minimum not isolated")
    if not (all(h[2].lo > 0 or h[5].hi < 0 for h in h0) and tube[5].hi < 0):
        raise UnverifiedStep("Extra line-up")
    if not (
        max(h[7].upper for h in h0) < 2
        and max(mag(h[8]) for h in h0) < 2
        and min(h[k].lower for h in h0 for k in range(9, 12)) > 0
    ):
        raise UnverifiedStep("Geometry check failed")
    pair = 3 - middle
    if not all(tube[9 + pair].upper < tube[9 + i].lower for i in range(3) if i != pair):
        raise UnverifiedStep("Incorrect middle")
    gap = 1 / max(h[k].upper for h in h0 for k in range(9, 12))
    rmin = low**2
    rmax = max(h[7].upper ** 2 for h in h0)

    def floor(h):
        # Independent bounds for every physical gap over this cell.
        a = max(low, h[7].lower)
        return a * a / max(x.upper for x in h[9:12])

    def clearance(h):
        kinetic = h[6].square() + sum(q.square() for q in h[3:6]) / 4
        return kinetic.lower / (2 * lu.dot(s.k, h[9:12]).upper)

    bounds = (
        rmin,
        rmax,
        min(map(floor, h0)),
        min(map(clearance, h0)),
        tube[-1].lower,
        tube[-1].upper,
        -tube[5].upper,
        high**2,
    )
    if min(bounds) <= 0:
        raise UnverifiedStep("Missing a geometric bound")
    if side:
        dy = dy[3:] + dy[:3]
    return Map(sign, middle, Y, dy, err, tube, gap, len(hulls), bounds)


def defect(left, right, *, correction=False):
    if (left.sign, left.label) != (right.sign, right.label):
        raise ValueError("Wrong pair")
    c = left.y
    for r in left, right:
        if (c[0] * r.tube[0] + c[1] * r.tube[1]).lo <= 0:
            raise UnverifiedStep("Projection not injective")

    def value(y):
        return (*endpoint(y), y[7], c[0] * y[1] - c[1] * y[0])

    def drow(y, p):
        return (*de(y, p), p[7], c[0] * p[1] - c[1] * p[0])

    def err(r):
        e = r.err
        rad = tuple(sum(map(abs, row)) + v for row, v in zip(transpose(r.dy), e))
        q = (
            sum(abs(r.y[i]) * e[j] for i, j in [(0, 4), (4, 0), (1, 3), (3, 1)])
            + rad[0] * rad[4]
            + rad[1] * rad[3]
        )
        return (e[2], e[6], q, e[7], abs(c[0]) * e[1] + abs(c[1]) * e[0])

    Z = (F(0),) * 5

    def gl(x, y, f=-1):
        return (x[0], y[0], x[1] + y[1], x[2] + y[2], x[3] + f * y[3], x[4] + f * y[4])

    rows = tuple(gl(drow(left.y, x), Z) for x in left.dy) + tuple(
        gl(Z, drow(right.y, x)) for x in right.dy
    )
    B = lu.inverse(transpose(rows[:3] + rows[6:9]))
    b = matvec(B, gl(value(left.y), value(right.y)))
    if correction:
        return tuple(-x for x in b)
    Y = mm(B, transpose(rows[3:6] + rows[9:]))
    v = matvec(tuple(tuple(map(abs, r)) for r in B), gl(err(left), err(right), 1))
    return tuple((abs(x), sum(map(abs, row)), w) for x, row, w in zip(b, Y, v))


def nominal_patch(s, C, co, step=F(1, 4), order=16):
    c = tuple(map(F, C))
    _, _, J, ends = nominal(s, 1, c, step, order)
    B = tuple(dyadic(row) for row in lu.inverse(J))
    L = len(co) // 2

    def create(i, label):
        y, cols = ends[i]
        d = transpose(mm(transpose(cols), B))
        return Map(
            1 - 2 * i,
            label,
            y,
            d if i == 0 else d[3:] + d[:3],
            (),
            pt(y, s.bits),
            F(0),
            0,
        )

    return (c, B), create(0, co[L]), create(1, co[L - 1])


def incident(W, sign):
    return (W[:-1], W[1:][::-1]) if sign == 1 else (W[:-1][::-1], W[1:])


def corrections(table):
    corr = {}
    n = len(next(iter(table)))
    for W in product((1, 2, 3), repeat=n + 1):
        for sign in (1, -1):
            a, b = incident(W, sign)
            half = 1 if sign == 1 else 2
            corr[W, sign] = defect(table[a][half], table[b][half], correction=True)
    return corr


def refine(table, corr):
    n = len(next(iter(table)))
    for W in product((1, 2, 3), repeat=n + 2):
        plus = corr[W[1:], 1][:3]
        minus = corr[W[:-1], -1][3:]
        c, B = table[W[1:-1]][0]
        delta = matvec(B, plus + minus)
        yield W, dyadic(tuple(x + y for x, y in zip(c, delta, strict=True)))


def recenter(table, corr):
    """Untrusted Newton correction using ranges over the two free letters."""
    for W, obj in table.items():
        c, B = obj[0]

        def pair(i, W=W):
            return corr[W + (i,), 1][:3] + corr[(i,) + W, -1][3:]

        d = tuple(
            (min(x) + max(x)) / 2 for x in transpose(tuple(pair(i) for i in (1, 2, 3)))
        )
        yield W, dyadic(tuple(x + y for x, y in zip(c, matvec(B, d), strict=True)))


ALPHABET = (1, 2, 3)


@dataclass(frozen=True)
class Bounds:
    sigma: F
    worst: tuple
    halves: int
    windows: int
    cells: int
    min_gap_ratio: F
    min_radius: F
    max_radius: F
    min_gap: F
    hill_fraction: F
    min_half_time: F
    max_half_time: F
    min_crossing_speed: F
    max_turn_radius: F


def records(masses, spin, seeds, radius=3, iterations=2):
    """Expand nine two-letter starting proposals to 3**(2*radius).

    The fixed precision predictor at this stage does no verification.
    """
    s = lu.model(masses, spin, 144)

    def data(points):
        return {W: nominal_patch(s, c, W) for W, c in points}

    h = data(seeds.items())
    if set(h) != set(product(ALPHABET, repeat=2)):
        raise ValueError("Need all nine two-letter guesses")
    for r in range(2, radius + 1):
        h = data(refine(h, corrections(h)))
        if r == 2:
            for _ in range(iterations):
                h = data(recenter(h, corrections(h)))
    return {W: row[0] for W, row in h.items()}


def prepare(center, B, widths):
    c = tuple(map(lu._rational, center))
    w = tuple(map(lu._rational, widths))
    if (
        len(c) != 6
        or len(w) != 3
        or min(w) <= 0
        or len(B) != 6
        or any(len(r) != 6 for r in B)
    ):
        raise ValueError("Expected six coordinates, six columns and three widths")
    mat = tuple(
        tuple(lu._rational(x) * a for x, a in zip(row, w * 2, strict=True)) for row in B
    )
    lu.inverse(mat)
    if any(c[j] <= sum(map(abs, mat[j])) for j in (4, 5)):
        raise UnverifiedStep("Nonpositive travel time")
    return c, mat


def bounds(s, table, widths, *, step=F(1, 9), order=19, parts=10, display=False):
    """Verify every signed (2r+1)-letter neighborhood, without sampling."""
    n = len(next(iter(table)))
    if n < 2 or n % 2 or set(table) != set(product(ALPHABET, repeat=n)):
        raise ValueError("Incomplete turn table")
    r = n // 2
    patches = {}
    for i, W in enumerate(product(ALPHABET, repeat=n)):
        c, B = prepare(*table[W], widths)
        for side in (0, 1):
            item = evaluate(
                s, 1, W[r - side], side, c, B, F(1), step, order, parts, guard=8
            )
            patches[W, 1 - 2 * side] = item
        if display and (i + 1) % 81 == 0:
            print("Validated turns", i + 1, "of", len(table), flush=True)
    sigma = F(0)
    worst = ()
    count = 0
    for W in product(ALPHABET, repeat=n + 1):
        for sign in (-1, 1):
            a, b = incident(W, sign)
            L, M = patches[a, sign], patches[b, sign]
            if not (L.sign == M.sign == sign and L.label == M.label == W[r]):
                raise UnverifiedStep("Label incidence")
            score = max(sum(row) for row in defect(L, M))
            if score >= 1:
                raise UnverifiedStep(f"No contraction on {sign} {W}")
            if score > sigma:
                sigma = score
                worst = W, sign
            count += 1
    stat = tuple(
        (max if j in (1, 5, 7) else min)(values)
        for j, values in enumerate(transpose(tuple(t.limits for t in patches.values())))
    )
    return Bounds(
        sigma,
        worst,
        len(patches),
        count,
        max(t.steps for t in patches.values()),
        min(t.gap for t in patches.values()),
        *stat,
    )

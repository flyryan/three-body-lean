"""Transport shared input perturbations through the all-pairs solver.

Each signed column is the effect of one uncertain input. Independent
remainders are added for products, inversion, rounding, and propagation.
The lift below is analytic on the certified polydisk.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from types import SimpleNamespace

from . import global_flow as gf
from . import global_variations as gv
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _ceil_div, _rational


def mag(x):
    return max(-x.lo, x.hi)


def up(x, b):
    return (x + (1 << b) - 1) >> b


@dataclass(frozen=True)
class Affine:
    c: I
    g: tuple
    r: int = 0

    @property
    def bits(self):
        return self.c.bits

    @property
    def extent(self):
        return self.r + sum(map(mag, self.g))

    @property
    def hull(self):
        h = self.extent
        return I(self.c.lo - h, self.c.hi + h, self.bits)

    def scalar(self, x):
        if isinstance(x, Affine):
            return x
        return Affine(
            x if isinstance(x, I) else I.point(x, self.bits),
            (I.point(0, self.bits),) * len(self.g),
        )

    def __neg__(self):
        return Affine(-self.c, tuple(-z for z in self.g), self.r)

    def __add__(self, y):
        y = self.scalar(y)
        return Affine(
            self.c + y.c,
            tuple(a + b for a, b in zip(self.g, y.g, strict=True)),
            self.r + y.r,
        )

    __radd__ = __add__

    def __sub__(self, y):
        return self + -y

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if isinstance(y, (int, F, I)):
            return self.scale(y)
        if not isinstance(y, Affine):
            return NotImplemented
        r = mag(self.c) * y.r + mag(y.c) * self.r + self.extent * y.extent
        return Affine(
            self.c * y.c,
            tuple(self.c * b + y.c * a for a, b in zip(self.g, y.g, strict=True)),
            up(r, self.bits),
        )

    __rmul__ = __mul__

    def __truediv__(self, x):
        return self.scale(1 / _rational(x))

    def scale(self, s):
        m = mag(s) if isinstance(s, I) else mag(I.point(s, self.bits))
        return Affine(
            self.c * s, tuple(a * s for a in self.g), up(m * self.r, self.bits)
        )

    def square(self):
        return self * self

    def _unary(self, x, d, b):
        # b encloses half the supremum of the second derivative's modulus.
        n = self.bits
        r = (mag(d) * self.r << n) + mag(b) * self.extent**2
        return Affine(x, tuple(d * t for t in self.g), up(r, 2 * n))

    def sqrt(self):
        domain = self.hull
        if domain.lo <= 0:
            raise UnverifiedStep("No square root on the input disk")
        x = self.c.sqrt()
        m = domain.sqrt().reciprocal()
        return self._unary(x, x.reciprocal() / 2, m.square() * m / 8)

    def reciprocal(self):
        domain = self.hull
        if domain.lo <= 0 <= domain.hi:
            raise UnverifiedStep("Zero in denominator disk")
        x = self.c.reciprocal()
        m = domain.reciprocal()
        return self._unary(x, -x.square(), m.square() * m)

    def split(self, bits):
        """Rounded intercept and signed linear coefficients plus residual."""
        n = self.bits - bits
        if n < 0:
            raise ValueError("Need higher precision input")
        h = (self.c, *self.g)
        mid = tuple((x.lo + x.hi + (1 << n)) >> (n + 1) for x in h)
        r = self.r + sum(
            max((z << n) - x.lo, x.hi - (z << n)) for z, x in zip(mid, h, strict=True)
        )
        return mid, _ceil_div(r, 1 << n)


def lift(data, positions, velocities, masses, gravity, widths, *, axis_factory=None):
    """Input order is row-major position, velocity, mass and gravity."""
    n = data.bits
    centers = (*gf.flatten(positions), *gf.flatten(velocities), *masses, gravity)
    if (
        len(centers) != 22
        or gf.prepare(positions, velocities, masses, gravity, n) != data
    ):
        raise ValueError("Expected matching nominal launch")
    if type(widths) in (int, F):
        widths = (widths,) * 22
    widths = tuple(map(_rational, widths))
    if len(widths) != 22 or min(widths) < 0:
        raise ValueError("Expected 22 nonnegative radii")

    def axis(j):
        if axis_factory is not None:
            return axis_factory(centers[j], widths[j], n, j)
        return Affine(
            I.point(centers[j], n),
            tuple(I.point(widths[j] if i == j else 0, n) for i in range(22)),
        )

    inputs = tuple(map(axis, range(22)))
    values = lift_axes(inputs)
    for v0, z in zip(data.state + data.coeff + (data.C,), values, strict=True):
        if not (v0 - (z.c if axis_factory is None else z.constant_box)).contains(0):
            raise UnverifiedStep("Different lift at center")
    return values


def lift_axes(inputs, *, positive_section=False):
    """Algebraic lift shared by the proof and the bounded runtime solver."""
    if len(inputs) != 22:
        raise ValueError("Expected 22 scalars")
    q = tuple(inputs[i : i + 3] for i in (0, 3, 6))
    v = tuple(inputs[i : i + 3] for i in (9, 12, 15))
    m = inputs[18:21]
    G = inputs[21]
    if min(a.hull.lo for a in (*m, G)) <= 0:
        raise ValueError("Mass or gravity may be nonpositive")
    zero = G.scalar(0)

    def largest(z):
        i = max(range(len(z)), key=lambda j: z[j].c.lo)
        if any(z[i].hull.lo <= x.hull.hi for j, x in enumerate(z) if j != i):
            raise UnverifiedStep("The selected maximum is not separated")
        return z[i]

    cm = gf.multiply(
        sum(m).reciprocal(), gf.vector_sum(gf.multiply(a, t) for a, t in zip(m, v))
    )
    p = tuple(gf.multiply(a, gf.diff(t, cm)) for a, t in zip(m, v))
    edges = tuple(gf.diff(q[j], q[i]) for i, j in gf.EDGES)
    r = tuple(gf.norm2(x).sqrt() for x in edges)
    R = sum(r)
    a = R.sqrt()

    def section(x, r):
        h, k = (r + x[2]) / 2, (r - x[2]) / 2
        upper = positive_section or h.c.lo >= k.c.lo
        root = (h if upper else k).sqrt()
        t = root.reciprocal() / 2
        if upper:
            return root, zero, x[0] * t, -x[1] * t
        return x[0] * t, x[1] * t, root, zero

    u = tuple(section(x, d) for x, d in zip(edges, r))
    U = tuple(gf.multiply(a.reciprocal(), z) for z in u)
    temp = gf.multiply(-1, p[0]), p[2], (zero,) * 3
    shift = gf.multiply(
        R.reciprocal(), gf.vector_sum(gf.multiply(d, z) for d, z in zip(r, temp))
    )
    P = tuple(gf.diff(z, shift) for z in temp)
    alpha = tuple(m[i].reciprocal() + m[j].reciprocal() for i, j in gf.EDGES)
    c = tuple(G * m[i] * m[j] for i, j in gf.EDGES)
    astar, cstar = largest(alpha), largest(c)
    C = ((astar * cstar).reciprocal() * 8).sqrt()
    g = tuple(
        -(m[(i + 2) % 3].square() * alpha[j] * alpha[k]).reciprocal().sqrt()
        for i, (j, k) in enumerate(gf.OTHERS)
    )
    d = tuple((b * astar.reciprocal()).sqrt() for b in alpha)
    k = tuple(b * cstar.reciprocal() for b in c)
    E = sum(b * gf.norm2(gf.diff(y, cm)) / 2 for b, y in zip(m, v)) - sum(
        b * z.reciprocal() for b, z in zip(c, r)
    )
    if E.hull.lo <= 0 <= E.hull.hi:
        raise UnverifiedStep("The energy sign is not separated")
    absE = E if E.c.lo > 0 else -E
    W = tuple(
        gf.multiply((b * cstar.reciprocal() / 2).sqrt(), gf.transpose(z, y))
        for z, y, b in zip(u, P, alpha)
    )
    h = (1 + sum(map(gf.norm2, W)) + absE * R * cstar.reciprocal()).sqrt().reciprocal()
    V = tuple(gf.multiply(h, w) for w in W)
    e = E * R * h.square() * cstar.reciprocal()
    f = absE * R * h.square() * cstar.reciprocal()
    values = gf.flatten(U) + gf.flatten(V) + (h, e, f, a, zero) + d + g + k + (C,)
    return values


def input_matrix(values, bits, nominal):
    rows = []
    independent = []
    for x, v in zip(values, nominal, strict=True):
        # Allow for the entire nominal uncertainty when subtracting the
        # reference lift. The affine intercept itself is not rounded here.
        z = Affine(x.c - v, x.g, x.r)
        row, r = z.split(bits)
        independent.append(r + abs(row[0]))
        rows.append(row[1:])
    return tuple(zip(*rows, strict=True)), tuple(independent)


def thicken(data, sections, inputs, *, bits=104, order=14, guard_bits=2):
    p = data.coeff + (data.C,)
    nominal = data.state + p
    matrices, radii = zip(*(input_matrix(item, bits, nominal) for item in inputs))
    nodes, outputs = gv._augmented_graph(data.bits)
    augmented = tuple(gv._parameter_step(s, p) for s in sections)
    tubes = gv.transport(
        nodes,
        outputs,
        augmented,
        radii,
        bits=bits,
        order=order,
        guard_bits=guard_bits,
        generators=matrices,
    )
    result = []
    for item, tube in zip(inputs, tubes, strict=True):
        if tube is None:
            result.append(None)
            continue
        hull = tuple(x.hull for x in item)
        values = SimpleNamespace(
            bits=data.bits, state=hull[: gf.N], coeff=hull[gf.N : -1], C=hull[-1]
        )
        cells = gv.widen(sections, tuple(row[: gf.N] for row in tube))
        result.append((values, cells, tube))
    return tuple(result)

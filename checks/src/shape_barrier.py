"""A trajectory-free cost of a syzygy on an incoming total collision.

A shell of small normalized areas separates a given shape from collinearity.
Convexity reduces its potential lower bound to a single circle in a disk.
The verification uses rational coverage and outward dyadic square roots.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from .collapse_action import check_gram, dynamics
from .validated_three_body import Interval as I, _rational, UnverifiedStep


@dataclass(frozen=True)
class Shell:
    masses: tuple
    gravity: F
    area: F
    kappa: I
    potential_floor: F
    arcs: int


def inertia_area(gram, masses, *, bits=128):
    x, y, z = check_gram(gram)
    (u, v, w), _, _ = dynamics(masses, 1)
    inertia = x * u + 2 * y * v + z * w
    return inertia, I.point((x * z - y * y) * (u * w - v * v) / inertia**2, bits).sqrt()


def _lengths(gram):
    x, y, z = gram
    return x, z, x + z - 2 * y


@lru_cache(maxsize=64)
def _prove_shell(masses, G, area, sectors, bits):
    _, (a, b, d), c = dynamics(masses, G)
    if not (0 < area < F(1, 2)) or sectors <= 0:
        raise ValueError("Invalid area or sector count")
    # The equilateral minimum must be outside the shell.
    _, sigma_eq = inertia_area((1, F(1, 2), 1), masses, bits=bits)
    if sigma_eq.lower <= area:
        raise UnverifiedStep("Band reaches the equilateral shape")

    def root(x):
        return I.point(x, bits).sqrt()

    kappa = G * root((sum(c) / G) ** 3 / sum(masses))
    s = root(1 - 4 * area * area)
    l11 = root(a)
    l21 = b * l11.reciprocal()
    l22 = root(d - b * b / a)
    # ell^T L where L L^T equals the inverse mass metric C.
    vectors = ((l11, I.point(0, bits)), (l21, l22), (l11 - l21, -l22))
    rows = tuple(
        ((x.square() + y.square()) / 2, (x.square() - y.square()) * s / 2, x * y * s)
        for x, y in vectors
    )
    floor = None
    for i in range(sectors):
        t = I.bounds(F(i, sectors), F(i + 1, sectors), bits)

        # On [0,1] the first coordinate decreases and the second increases.
        # Exact endpoint ranges avoid dependency in each parameter interval.
        def pt(t):
            return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)

        xl, yl = pt(t.lower)
        xr, yr = pt(min(F(1), t.upper))
        x = I.bounds(xr, xl, bits)
        y = I.bounds(yl, yr, bits)
        for _ in range(4):
            U = F(0)
            for (base, p, q), k in zip(rows, c):
                upper = (base + p * x + q * y).upper
                U += k / I.point(upper, bits).sqrt().upper
            floor = U if floor is None else min(floor, U)
            x, y = -y, x
    return Shell(masses, G, area, kappa, I.point(floor, bits).lower, 4 * sectors)


def shell(masses, gravity=1, area=F(1, 4), *, sectors=128, bits=128):
    """Lower bound on normalized potential for all shapes up to this area."""
    return _prove_shell(
        tuple(map(_rational, masses)),
        _rational(gravity),
        _rational(area),
        sectors,
        bits,
    )


@dataclass(frozen=True)
class Barrier:
    normalized_upper: F
    available: F
    required: F
    nonnegative_energy: bool

    @property
    def excludes_syzygy(self):
        return self.required > self.available


def compare(band, gram, *, d_upper=None, energy_floor=0):
    """Test for exclusion of any syzygy before collapse.

    With energy_floor>=0 the conclusion is global in forward time. With
    energy_floor<0 the comparison is only for a collapse on the current
    monotone incoming arc. Optional d_upper must be a proved upper bound
    on (I'/2)^2/(2 sqrt(I))-E sqrt(I). The default works at every velocity.
    """
    bits = band.kappa.bits

    def root(x):
        return I.point(x, bits).sqrt()

    gram = check_gram(gram)
    inertia, area = inertia_area(gram, band.masses, bits=bits)
    _, _, charges = dynamics(band.masses, band.gravity)
    r = root(inertia)
    d = r.upper * sum(
        k * root(gap).reciprocal().upper for k, gap in zip(charges, _lengths(gram))
    )
    if d_upper is not None:
        d = min(d, _rational(d_upper))
    E = _rational(energy_floor)
    fraction = 1 + min(F(0), E) * r.upper / band.kappa.lower
    available = root(max(0, d)).upper - band.kappa.sqrt().lower
    required = F(0)
    if d < band.potential_floor and fraction > 0:
        cost = root(fraction * (band.potential_floor - d)).lower / 2
        required = cost * (min(area.lower, band.area) + band.area)
    return Barrier(d, available, required, E >= 0)

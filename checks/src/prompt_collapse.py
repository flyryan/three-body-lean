"""Exclude line-ups in a whole interval of energies up to a finite deadline.

See docs/drafts/prompt_collapse.md. A scalar differential envelope controls
all velocities in a kinetic sphere simultaneously. Every comparison is
rational with outward rounding. No Newton trajectories are supplied.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt

from .collapse_action import dynamics, spatial_gram
from .shape_barrier import shell
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


@dataclass(frozen=True)
class Geometry:
    masses: tuple
    gravity: F
    gram: tuple
    inertia: F
    kappa2: F
    # Dimensionless potential and half chord to the equilateral pole
    potential: I
    chord: I
    pole: I
    spread: F
    variance: I


def geometry(positions, masses, gravity, bits=128):
    x, y, z = gram = spatial_gram(positions)
    masses = tuple(map(_rational, masses))
    gravity = _rational(gravity)
    (u, v, w), _, charges = dynamics(masses, gravity)
    det = u * w - v * v
    inertia = u * x + 2 * v * y + w * z
    P = sum(charges) / gravity / sum(masses)
    kappa2 = sum(charges) ** 3 / (sum(masses) * gravity)

    def root(a):
        return I.point(a, bits).sqrt()

    pole = root(3 * det / P**2)
    normalized = root(inertia / kappa2) * sum(
        c * root(d).reciprocal()
        for c, d in zip(charges, (x, z, x - 2 * y + z), strict=True)
    )
    s2 = (x + z - y - root(3 * (x * z - y * y))) * (det / (inertia * P))
    chord = I.bounds(max(F(0), s2.lower), s2.upper, bits).sqrt()
    # P is the inertia at unit side. Edge i omits body i.
    k = tuple(P * sum(1 / masses[j] for j in range(3) if j != i) / 2 for i in range(3))
    h = tuple(c / sum(charges) for c in reversed(charges))

    def dot(i, j):
        if i == j:
            return k[i] * k[i]
        return P * P / (2 * masses[3 - i - j] ** 2) - k[i] * k[j]

    trace = sum(v * b * b for v, b in zip(h, k, strict=True))
    norm2 = sum(h[i] * h[j] * dot(i, j) ** 2 for i in range(3) for j in range(3))
    largest = (trace + root(2 * norm2 - trace * trace)) / 2
    return Geometry(
        masses, gravity, gram, inertia, kappa2, normalized, chord, pole, max(k), largest
    )


# All integers used for scalar quantities below are in units 1/Q.
Q = 1 << 54


def _up(a, b):
    return -(-a // b)


def _ceil(x):
    return _up(Q * x.numerator, x.denominator)


def _floor(x):
    return Q * x.numerator // x.denominator


def _potential(s, k, L):
    a = Q * Q - 2 * s * k
    if a <= 0:
        raise UnverifiedStep("Reached the limit of the shape-potential bound")
    r = isqrt(a)
    return Q + _up(2 * s * s * L * (r + 2 * Q), r * (r + Q) ** 2)


def _step(a, b, d, D, s, clock, k, L, first):
    """Propagate from a to b. The initial z may be anywhere in the first cell."""
    h = b - a
    z = max(abs(a), abs(b))
    sq = _up(z * z, 2 * Q)
    # Try to close a self-consistent upper barrier. Only the two lower
    # inputs d and x and the upper input s control the derivatives.
    ds = dd = 0
    for _ in range(9):
        low = d - dd
        x = low - sq
        W = max(0, _potential(s + ds, k, L) - low)
        den = x - W
        if den <= 0:
            raise UnverifiedStep("Inward speed may stop increasing")
        shape = _up((isqrt(2 * W * Q) + 1) * h, den)
        loss = _up(max(0, b) * W * h, den * Q)
        if shape < ds and loss < dd:
            gain = _up(max(0, -a) * W * h, den * Q)
            time = 0 if first else h * isqrt(x * Q) // Q
            return d - loss, D + gain, s + shape, clock + time
        ds = shape + 1 + shape // 20
        dd = loss + 1 + loss // 20
    raise UnverifiedStep("Refine the speed mesh")


def _margin(x, clock):
    # Lower bound for t - F_1(x) from the first two arcsine terms.
    if not 0 < x < Q:
        return -10 * Q
    l = isqrt((Q - x) * Q)
    q = _up(355 * Q, 226) - l - l**3 // (6 * Q * Q) - l * isqrt(x * Q) // Q
    return clock - _up(max(0, q) * Q, isqrt(2 * Q * Q))


@dataclass(frozen=True)
class Guard:
    geometry: Geometry
    ratio_floor: F
    deadline: F
    strips: int
    cells: int
    chord_max: F
    radial_max: F
    d_max: F
    margin: F
    shell: F
    area: F

    def covers(self, energy):
        h = -_rational(energy)
        return (
            h > 0
            and h * h * self.geometry.inertia
            >= self.ratio_floor**2 * self.geometry.kappa2
        )


def guard(
    positions,
    masses,
    gravity,
    ratio_floor=F(1),
    *,
    start_bits=8,
    step_bits=10,
    area=F(1, 4),
    sectors=128,
    deadline=F(1),
    standard=False,
):
    """Return a sufficient proof that every collapse by deadline*P is direct.

    The conclusion covers -H with H*R/kappa >= ratio_floor. If the
    kinetic sphere is empty, there are trivially no velocities.
    """
    g = geometry(positions, masses, gravity)
    lo, area, deadline = map(_rational, (ratio_floor, area, deadline))
    if (
        not 0 < lo <= g.potential.upper
        or deadline < 1
        or not 1 <= start_bits <= step_bits <= 40
    ):
        raise ValueError(
            "Need a feasible positive floor, deadline >=1 and valid bit counts"
        )
    band = shell(g.masses, g.gravity, area, sectors=sectors)
    lower = band.potential_floor / band.kappa.upper
    k, L = _ceil(g.spread), _ceil(g.variance.upper)
    base = _floor(lo)
    U = _ceil(g.potential.upper)
    init = _ceil(g.chord.upper)
    p = g.pole.lower
    if standard:
        if not standard_region(g, lower) or area != F(1, 4):
            raise UnverifiedStep("Outside the standard comparison")
        k, L, U, init = map(_ceil, (F("1.06"), F(".534"), F("1.012"), F(".117")))
        p = F(".997")
        lower = F("1.12")
    zmax = isqrt(2 * (U - base) * Q) + 1
    step = Q >> step_bits
    width = Q >> start_bits
    N = _up(zmax, width)
    cells = 0
    shape = rad = peak = 0
    margin = 10 * Q
    slack = _ceil((deadline - 1) * 355 / 113 * Q / isqrt(2 * Q * Q))
    for i in range(-N, N):
        a, b = i * width, (i + 1) * width
        d = base + min(a * a, b * b) // (2 * Q)  # zero is a mesh boundary
        D = U
        s = init
        t = 0
        first = True
        while b <= 2 * Q:
            try:
                d, D, s, t = _step(a, b, d, D, s, t, k, L, first)
            except UnverifiedStep as e:
                raise UnverifiedStep(f"Initial speed strip {i}: {e}") from e
            cells += 1
            first = False
            x = D - b * b // (2 * Q)
            if b > 0 and x < Q and _margin(x, t) > slack:
                shape = max(s, shape)
                rad = max(rad, x)
                peak = max(peak, D)
                margin = min(margin, _margin(x, t))
                break
            a, b = b, b + step
        else:
            raise UnverifiedStep("Horizon of the comparison not reached")

    s, x, D, m = (F(a, Q) for a in (shape, rad, peak, margin))

    def root(a):
        return I.point(a, 128).sqrt()

    if s >= F(1, 2):
        raise UnverifiedStep("Shape chord too large")
    if p * (1 - 2 * s * s) - 2 * s * root(1 - p * p).upper <= 2 * area:
        raise UnverifiedStep("Cannot keep the first leg out of the shell")
    if D >= lower or root(D).upper - 1 >= area * root((1 - x) * (lower - D)).lower:
        raise UnverifiedStep("Insufficient syzygy cost on the last leg")
    return Guard(g, lo, deadline, 2 * N, cells, s, x, D, m, lower, area)


def standard_region(g, lower):
    """Dimensionless box used for the uniform theorem (quarter-area shell)."""
    return (
        g.potential.upper <= F("1.012")
        and g.chord.upper <= F(".117")
        and g.pole.lower >= F(".997")
        and g.spread <= F("1.06")
        and g.variance.upper <= F(".534")
        and lower >= F("1.12")
    )

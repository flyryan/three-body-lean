"""Certifying both direct launches at weakly negative energy.

See docs/TwoLaunches.md for the universal theorem. Suggested
durations are only proposals. The existence enclosures are retested in
exact arithmetic, and only an all-launch comparison excludes a line-up.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import asin, factorial, sqrt

from .collapse_action import check_gram, dynamics, spatial_gram
from .direct_collapse import DirectBracket, grid, solve
from .real_bounds import pi
from .shape_barrier import compare, inertia_area, shell
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


def _sincos(x, odd, n):
    # Exact alternating enclosure at 2 <= x <= 5/2, using terms past
    # the initially increasing pair. The first omitted term bounds the tail.
    a = x**odd
    s = a
    for j in range(1, n):
        k = 2 * j + odd
        a = -a * x * x / (k * (k - 1))
        s += a
    k = 2 * n + odd
    t = s - a * x * x / (k * (k - 1))
    return min(t, s), max(t, s)


@lru_cache(maxsize=4)
def threshold(bits=128):
    """Enclose the constants of (NC1) with exact trigonometric signs."""
    if not isinstance(bits, int) or bits < 16:
        raise ValueError("At least 16 fractional bits")
    lo, hi = F(2), F(5, 2)
    n = 12
    while hi - lo > F(1, 1 << (bits + 2)):
        x = (lo + hi) / 2
        a, b = _sincos(x, 1, n)
        if 3 * a > x:
            lo = x
        elif 3 * b < x:
            hi = x
        else:
            n *= 2
    while True:
        x = (1 - _sincos(lo, 0, n)[1]) / 2
        y = (1 - _sincos(hi, 0, n)[0]) / 2
        if y - x <= F(1, 1 << bits):
            break
        n *= 2
    return I.bounds(lo, hi, bits), I.bounds(x, y, bits)


@dataclass(frozen=True)
class Region:
    gram: tuple
    masses: tuple
    gravity: F
    energy: F
    ratio: I
    period: I
    cutoff: I

    @property
    def count(self):
        if self.ratio.upper <= self.cutoff.lower:
            return 2
        return None

    @property
    def windows(self):
        """Outer brackets for the two roots, for the guaranteed region."""
        if self.count != 2:
            raise UnverifiedStep("Two-solution test inconclusive")
        return (F(0), self.period.upper / 4), (
            3 * self.period.lower / 4,
            6 * self.period.upper,
        )


def region(gram, masses, gravity, energy, *, bits=128):
    H = check_gram(gram)
    m = tuple(map(_rational, masses))
    G = _rational(gravity)
    _, _, c = dynamics(m, G)
    e = _rational(energy)
    if e >= 0:
        raise ValueError("Strictly negative energy required")
    K2 = sum(c) ** 3 / (sum(m) * G)
    j = inertia_area(H, m, bits=bits)[0]
    x = I.point(e * e * j / K2, bits).sqrt()
    period = pi(bits) * I.point(K2 / (-2 * e**3), bits).sqrt()
    return Region(H, m, G, e, x, period, threshold(bits)[1])


@dataclass(frozen=True)
class EarlyTest:
    area: F
    available: F
    required: F

    @property
    def direct_only(self):
        return self.required > self.available


def early_test(data, *, levels=34, sectors=128):
    """Add the shape costs of disjoint height bands on the early passage.

    Covers *all* collapses before P/2 if the ratio is less than one.
    A false result leaves open the existence of a prior line-up.
    """
    if not isinstance(levels, int) or levels < 1:
        raise ValueError("Positive level count")
    if data.ratio.upper >= 1:
        raise UnverifiedStep("Outside the early-passage test")
    b = data.ratio.bits
    a = inertia_area(data.gram, data.masses, bits=b)[1].lower
    p = inertia_area((1, F(1, 2), 1), data.masses, bits=b)[1].lower
    # Work strictly below both areas so that each band is traversed twice.
    top = F(99, 100) * min(a, p)
    left = F(0)
    cost = F(0)
    for i in range(1, levels + 1):
        right = i * top / levels
        test = compare(
            shell(data.masses, data.gravity, right, sectors=sectors, bits=b),
            data.gram,
            energy_floor=data.energy,
        )
        # The single-shell cost uses both passages, each of width right.
        arc = I.point(1 - 4 * left * left, b).sqrt().upper
        cost += test.required * (right - left) / (right * arc)
        left = right
    return EarlyTest(top, test.available, cost)


@dataclass(frozen=True)
class Pair:
    data: Region
    short: DirectBracket
    long: DirectBracket

    @property
    def launches(self):
        return self.short.launch, self.long.launch

    def exclude(self, positions, velocities, drift=(0, 0, 0)):
        """Exclude any direct match at the certified energy and center velocity."""
        if len(velocities) != 3 or any(len(v) != 3 for v in velocities):
            raise ValueError("Three spatial velocities required")
        return all(
            any(
                not v.contains(_rational(x))
                for a, z in zip(velocities, c.velocities(positions, drift), strict=True)
                for x, v in zip(a, z, strict=True)
            )
            for c in self.launches
        )


def assemble(data, first, last):
    """Combine proofs for the same inputs, with a strict interval separation."""
    if data.count != 2:
        raise UnverifiedStep("Two-solution test inconclusive")
    for w in (first, last):
        c = w.launch
        if (w.quantity, w.target, c.gram, c.masses, c.gravity) != (
            "energy",
            data.energy,
            data.gram,
            data.masses,
            data.gravity,
        ):
            raise ValueError("Different problem in launch certificate")
    if not (
        4 * first.launch.stop < data.period.lower
        and 4 * last.launch.start > 3 * data.period.upper
        and first.left.lower > data.energy > first.right.upper
        and last.left.upper < data.energy < last.right.lower
    ):
        raise UnverifiedStep(
            "Separated certified roots with the two slope signs needed"
        )
    return Pair(data, first, last)


def both(
    positions,
    masses,
    gravity,
    energy,
    *,
    radius=F(1, 10**11),
    length=80,
    order=24,
    finest=6,
    digits=38,
    bits=256,
):
    """Search with no time hints. Only the final brackets carry proof.

    The secant proposal uses the equilateral time comparison. It may
    fail on extremely thin or poorly scaled data, leaving the analytic
    count intact.
    """
    d = region(spatial_gram(positions), masses, gravity, energy)
    if d.count != 2:
        raise UnverifiedStep("Outside the proved two-launch interval")
    ratio = float(d.ratio.upper)
    P = float(d.period.upper)
    theta = 2 * asin(sqrt(ratio))
    # Avoid loss of precision in the small Kepler time difference.
    delta = sum(
        (-1) ** (k + 1) * theta ** (2 * k + 1) / factorial(2 * k + 1)
        for k in range(1, 18)
    )
    a = P * delta / (2 * 3.141592653589793)

    def trial(x, y):
        t, u = F(x).limit_denominator(10**12), F(y).limit_denominator(10**12)
        return solve(
            positions,
            d.masses,
            d.gravity,
            "energy",
            d.energy,
            t,
            u,
            radius=radius,
            widths=grid(length, finest),
            order=order,
            digits=digits,
            finest=finest,
            bits=bits,
        )

    short = trial(0.9 * a, a * 1.001)
    long = trial(P - 1.05 * a, P - 0.7 * a)
    return assemble(d, short, long)

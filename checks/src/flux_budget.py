"""Advance probability bounds for the ensembles in docs/drafts/forecast_probability.md.

Time is in units t * sqrt(kappa), centered energy in units E / kappa.
The risk covers the whole indicated interval, without orbit sampling.
All returned upper bounds use exact rational or directed dyadic arithmetic.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt

from .real_bounds import log, pi
from .validated_three_body import Interval, _rational

# k = number of free velocity components after removing translations.
# Second entry bounds the L^((k-1)/2) norm of the reciprocal of a
# projected unit vector. Third and fourth enter omega_(k-1)/area(S^(k-1)).
_MODELS = {
    "zero": (3, F(2), 1, 4),
    "plane": (4, F(63, 25), 2, 3),
    "space": (6, F(241, 100), 8, 15),
}


def _root(x, bits, upper=True):
    x = F(x)
    if x < 0:
        raise ValueError("Negative square root")
    # Keep relative accuracy even with a very small argument.
    n = bits + max(0, (x.denominator.bit_length() - x.numerator.bit_length() + 1) // 2)
    z = x.numerator << (2 * n)
    y = isqrt(z // x.denominator)
    return F(y + (upper and y * y * x.denominator != z), 1 << n)


def _power(x, k, bits):
    """Upper bound x^(k/2), x >= 0."""
    if x < 0 or k < 0:
        raise ValueError("Nonnegative power required")
    return F(x) ** (k // 2) * (_root(x, bits) if k % 2 else 1)


def _log_plus(x, bits):
    return log(Interval.point(max(1, x), bits)).upper


@dataclass(frozen=True)
class Rate:
    """P(min R < r before H) <= H * flux(r), 0 < r <= 1."""

    energy: F
    k: int
    potential: F
    flux_factor: F
    bits: int

    @property
    def exponent(self):
        return F(self.k - 1, 2)

    def flux(self, radius):
        r = _rational(radius)
        if r <= 0:
            raise ValueError("Positive radius required")
        return self.flux_factor * _power(
            r * (self.potential + max(self.energy, 0) * r), self.k - 1, self.bits
        )

    def volume(self, radius):
        """Upper bound on max density times the Liouville volume inside r."""
        r = _rational(radius)
        if r <= 0:
            raise ValueError("Positive radius required")
        p = self.exponent
        q = (self.potential + max(self.energy, 0) * r) / (1 + self.energy)
        return (
            F(3, 2)
            * _power(q, self.k - 2, self.bits)
            * _power(r, self.k + 2, self.bits)
            / (p + F(3, 2))
        )

    def risk(self, radius, horizon=None):
        """Upper bound for reaching r <= 1. None denotes all future times."""
        r = _rational(radius)
        if not 0 < r <= 1:
            raise ValueError("Clearance must belong to (0,1]")
        h = None if horizon is None else _rational(horizon)
        if h is not None and h < 0:
            raise ValueError("Negative horizon")
        if self.energy >= 0:
            t = _root(2 * (2 - r), self.bits) * (2 + 2 * r) / 3
            h = t if h is None else min(t, h)
        if h is None:
            raise ValueError("Use a finite horizon at negative energy")
        return min(F(1), h * self.flux(r))

    def clearance_bits(self, target, horizon=None):
        """Find b with probability of entering R < 2^-b at most target."""
        delta = _rational(target)
        if not 0 < delta < 1:
            raise ValueError("Require 0 < target < 1")
        low, high = -1, 1
        while self.risk(F(1, 1 << high), horizon) > delta:
            low, high = high, 2 * high
        while high > low + 1:
            b = (high + low) // 2
            if self.risk(F(1, 1 << b), horizon) > delta:
                low = b
            else:
                high = b
        return high

    def positive_clock(self, target, horizon):
        """All-horizons confidence event, evaluated at one positive H."""
        h = _rational(horizon)
        if self.energy < 0 or h <= 0:
            raise ValueError("Need nonnegative energy and positive horizon")
        b = self.clearance_bits(target)
        # 2 log^+ [(H/4)^(2/3) / m] = 2/3 log^+ [(H/4)^2 / m^3].
        return (
            4
            + 2 * _log_plus(4, self.bits)
            + F(2, 3) * _log_plus((h / 4) ** 2 * (1 << (3 * b)), self.bits)
        )

    def block_clock(self, target, radius=None):
        """All prefixes. Return (lower block duration, clock cost per block).

        With probability at least 1-target, *simultaneously* for every H>0,
        intrinsic cost <= cost per block times ceil(H / lower duration).
        """
        delta = _rational(target)
        if not 0 < delta < 1:
            raise ValueError("Require 0 < target < 1")
        if radius is None:
            if self.energy >= 0:
                raise ValueError("Choose a block radius or use positive_clock")
            radius = -1 / (4 * self.energy)
        a = _rational(radius)
        if a <= 0 or 4 * self.energy * a < -1:
            raise ValueError("Block radius violates the virial hypothesis")
        lower = 4 * a * _root(a, self.bits, False)
        upper = 4 * a * _root(a, self.bits)
        c = upper * self.flux(a) + self.volume(a)
        average = (1 + _log_plus(c / delta, self.bits)) / self.exponent
        return lower, 4 + 2 * _log_plus(4, self.bits) + 2 * average


def ensemble(masses, energy, model="zero", bits=96):
    """Uniform radius [1,2], trimmed uniform position shape and velocity direction.

    model="zero" samples the fixed zero-spin level in a plane. "plane" and
    "space" use unrestricted centered velocities in the indicated dimension.
    """
    m = tuple(map(_rational, masses))
    e = _rational(energy)
    if len(m) != 3 or min(m) <= 0 or e < F(-3, 8):
        raise ValueError("Three positive masses and energy >= -3/8 required")
    if not isinstance(bits, int) or bits < 32 or model not in _MODELS:
        raise ValueError("Invalid bits or ensemble")
    k, norm, num, den = _MODELS[model]
    pairs = [(m[i], m[(i + 1) % 3]) for i in range(3)]
    w = sum(x * y for x, y in pairs)
    pm = w / sum(m)
    c = sum(x * y / w * _root(x * y / ((x + y) * pm), bits) for x, y in pairs)
    omega = F(num, den) if k == 3 else F(num, den) / pi(bits).lower
    base = F(3, 2) * omega * _root(2, bits) * _power(1 / (1 + e), k - 2, bits)
    return Rate(e, k, norm * min(F(1), c), base, bits)

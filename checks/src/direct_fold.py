"""Certify the entire direct energy count for a region of starting triangles.

The geometry checks are independent of trajectories and of duration. See
docs/drafts/direct_fold.md. The optional numerical search uses the rational
action checker in collapse_action.py on each interval it returns.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import pi as float_pi
from math import sqrt

from .collapse_action import Certificate, certify, dynamics, spatial_gram
from .collapse_trial import proposal
from .direct_collapse import dilation, grid
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


@dataclass(frozen=True)
class Domain:
    gram: tuple
    masses: tuple
    gravity: F
    inertia: F
    potential: I
    kappa2: F
    radius: F
    determinant: F
    symmetric: bool

    @property
    def covered(self):
        """Strict convexity of E(T) as a function of 1/T² follows."""
        r = self.radius
        return self.symmetric or (
            r * r * (2 - r * r) < 1 - r * r and (2 - r * r) * self.determinant > 1
        )

    def strong(self, t):
        """Uniform positive lower bound for d²E/du², 0 < u <= 1/t²."""
        if not self.covered:
            raise UnverifiedStep("Outside the curvature tests")
        t = _rational(t)
        if t <= 0:
            raise ValueError("Need a positive lower time bound")
        a = 2 * self.inertia / (3 * t * t) + 3 * self.potential.upper
        return self.kappa2 * t * t / (15 * a * a)


def meridian(m, lo, hi, bits=128):
    """Test the diagonal isosceles comparison on the whole theta-range."""
    m, lo, hi = map(_rational, (m, lo, hi))
    if not (0 < lo <= hi < 1 and m > 0):
        raise ValueError("Expected positive apex ratio and 0<lo<=hi<1")
    a, b = F(0), F(1)
    for _ in range(bits):
        w = (a + b) / 2
        if 8 * m * w**5 + 5 * w * w - 3 < 0:
            a = w
        else:
            b = w
    # The minimum occurs at the clamped positive root squared.
    p, q = (max(lo, min(hi, z * z)) for z in (a, b))
    upper_root = I.point(q, bits).sqrt().upper
    lower = p / (1 - p) + 1 / (4 * m * q * upper_root * (1 - p))
    return hi / (1 - hi) <= lower


def domain(positions, masses, gravity, *, bits=144):
    """A sufficient exact test. Failure has no implication about multiplicity."""
    H = spatial_gram(positions)
    masses = tuple(map(_rational, masses))
    gravity = _rational(gravity)
    (a, b, d), _, c = dynamics(masses, gravity)
    x, y, z = H
    inertia = a * x + 2 * b * y + d * z
    # Squared lengths and pair coefficients in the same order.
    lengths = (x, z, x + z - 2 * y)
    potential = sum(
        s * I.point(w, bits).sqrt().reciprocal()
        for s, w in zip(c, lengths, strict=True)
    )
    kappa2 = sum(c) ** 3 / (sum(masses) * gravity)
    L = max(masses) / min(masses)
    # Use the actual largest and smallest dual squared norms.
    f = tuple(
        F(1) / i + F(1) / j
        for i, j in (
            (masses[0], masses[1]),
            (masses[0], masses[2]),
            (masses[1], masses[2]),
        )
    )
    B = max(f) / min(f)
    r2 = 1 - 4 * (x * z - y * y) * (a * d - b * b) / inertia**2
    r = min(F(1), max((B - 1) * (1 + L), I.point(r2, bits).sqrt().upper))
    det = F(0)
    if r < 1:
        g = (1 + r) / (1 - r)
        p = (L * g - 1) / (L * g + 1)
        W = L * I.point(B * g, bits).sqrt().upper
        det = (
            F(27, 32)
            * (1 - p * p) ** 3
            / (1 - 3 * p * p / 4 + p**3 / 4) ** 2
            * 27
            * W
            / (2 + W) ** 3
        )
    iso = False
    for i, j, k in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        if masses[i] == masses[j] and lengths[2 - i] == lengths[2 - j]:
            theta = lengths[2 - k] / (4 * lengths[2 - i])
            iso |= meridian(
                masses[k] / masses[i], min(theta, F(1, 4)), max(theta, F(1, 4)), bits
            )
    return Domain(H, masses, gravity, inertia, potential, kappa2, r, det, iso)


@dataclass(frozen=True)
class Fold:
    data: Domain
    launch: Certificate
    energy: I
    middle: F
    samples: tuple
    anchor: Certificate

    @property
    def refined(self):
        return widen(self.anchor, self.launch.stop)

    def count(self, energy):
        """Number of direct launches only. None means refine the fold box."""
        e = _rational(energy)
        if e >= 0:
            return 1
        if e > self.energy.upper:
            return 2
        if e < self.energy.lower:
            return 0
        return None


def check_fold(data, samples, launch):
    """Enclose the global minimum from three point values and one clock box."""
    if not data.covered:
        raise UnverifiedStep("Outside the curvature tests")
    left, mid, right = samples
    for p in (left, mid, right, launch):
        if (p.gram, p.masses, p.gravity) != (data.gram, data.masses, data.gravity):
            raise ValueError("Different problem in a clock certificate")
    if not (
        launch.start
        == left.start
        == left.stop
        < mid.start
        == mid.stop
        < right.start
        == right.stop
        == launch.stop
    ):
        raise ValueError("Expected three ordered times and the full duration box")
    a, b, c = (p.energy() for p in (left, mid, right))
    if not (b.upper < min(a.lower, c.lower, 0)):
        raise UnverifiedStep("No strict minimum bracket")
    x, y, z = (1 / p.start**2 for p in (left, mid, right))
    # Extrapolate each upper secant across the opposite half-bracket.
    loss = max(
        (a.upper - b.lower) * (y - z) / (x - y), (c.upper - b.lower) * (x - y) / (y - z)
    )
    lower = max(b.lower - loss, launch.energy().lower, -data.potential.upper)
    if lower > b.upper:
        raise ArithmeticError("Inconsistent enclosures")
    return Fold(
        data, launch, I.bounds(lower, b.upper, launch.bits), mid.start, (a, b, c), left
    )


def prove_fold(data, times, *, length=94, finest=6, order=30, digits=48, bits=320):
    times = tuple(map(_rational, times))
    if len(times) != 3 or not 0 < times[0] < times[1] < times[2]:
        raise ValueError("Expected three positive increasing durations")
    if not data.covered:
        raise UnverifiedStep("Outside the curvature tests")
    params = data.gram, data.masses, data.gravity
    samples = []
    for t in times:
        poly = proposal(
            *params, t, widths=grid(length, finest), order=order, digits=digits
        )
        samples.append(certify(poly, *params, t, bits=bits))
    launch = certify(poly, *params, times[0], until=times[2], bits=bits)
    return check_fold(data, samples, launch)


def _estimate(data, t, guess, widths):
    """A rational evaluation of unverified proposal centers. Search use only."""
    params = data.gram, data.masses, data.gravity
    trial, guess = proposal(
        *params, t, widths=widths, order=17, digits=29, guess=guess, return_guess=True
    )
    center = tuple(sum(q[::2]) - sum(q[1::2]) for q in trial[0].coefficients[3:])
    mock = Certificate(*params, t, t, center, F(0), F(0), F(0), F(0), 0, 160)
    e = mock.energy()
    return (e.lower + e.upper) / 2, guess


def _round(x, unit):
    return unit * round(x / unit)


def search(data, *, width=F(1, 10**9), **options):
    """Numerical proposal by shrinking parabolic interpolation, then proof."""
    if not data.covered:
        raise UnverifiedStep("Outside the curvature tests")
    width = _rational(width)
    if width <= 0:
        raise ValueError("Positive half width required")
    h = sqrt(float(data.kappa2 / data.inertia))
    start = F(float_pi * sqrt(float(data.kappa2) / (8 * h**3))).limit_denominator(
        10**14
    )
    guess = None
    t = start
    mesh = grid(48, 6)
    for d in (15, 60, 700, 20000, 500000):
        a = start / d
        values = []
        for v in (t - a, t, t + a):
            e, guess = _estimate(data, v, guess, mesh)
            values.append(e)
        l, c, r = values
        if l + r <= 2 * c:
            raise UnverifiedStep("Nonpositive trial curvature")
        t = _round(t + a * (l - r) / (2 * (l + r - 2 * c)), start / 10**16)
    mid = _round(t, width / 16)
    return prove_fold(data, (mid - width, mid, mid + width), **options)


@dataclass(frozen=True)
class VariationBound:
    """A clock interval using one original polynomial certificate at its left end."""

    anchor: Certificate
    stop: F
    extra: F

    @property
    def scaled_momentum_slope(self):
        t = self.anchor.start
        return self.extra / (self.stop + t) / (self.stop - t) if self.stop > t else None

    @property
    def start(self):
        return self.anchor.start

    @property
    def gram(self):
        return self.anchor.gram

    @property
    def masses(self):
        return self.anchor.masses

    @property
    def gravity(self):
        return self.anchor.gravity

    @property
    def bits(self):
        return self.anchor.bits

    @property
    def scaled(self):
        return tuple(
            I.bounds(p.lower - self.extra, p.upper + self.extra, self.bits)
            for p in self.anchor.scaled
        )

    @property
    def duration(self):
        return I.bounds(self.start, self.stop, self.bits)

    def energy(self):
        return Certificate.energy(self)

    def velocities(self, positions, drift=(0, 0, 0)):
        return Certificate.velocities(self, positions, drift)


def widen(point, until):
    """A bound linear in squared clock width. Requires no shape restriction."""
    t = point.start
    v = _rational(until)
    if point.stop != t or v < t:
        raise ValueError("A point certificate and an equal or later time are required")
    A = 2 * dilation(point).upper / t - 3 * point.energy().lower
    x, y, z = point.gram
    if not A > 0:
        raise ArithmeticError("Invalid action bound")
    return VariationBound(point, v, (v * v - t * t) * A * max(x, z) / (x * z - y * y))


@dataclass(frozen=True)
class Crossing:
    energy: F
    clock: VariationBound
    endpoint: Certificate

    @property
    def short(self):
        return self.clock.anchor.energy().lower > self.energy


def certify_crossing(
    data, energy, left, right, *, order=28, digits=46, length=84, finest=6, bits=288
):
    """Prove strict crossing and read out the whole velocity using the slope lemma."""
    left, right, e = map(_rational, (left, right, energy))
    if not 0 < left < right:
        raise ValueError("Need ordered times")
    if not data.covered or e >= 0:
        raise UnverifiedStep("Outside the direct negative fold problem")
    samples = []
    for t in (left, right):
        params = data.gram, data.masses, data.gravity, t
        poly = proposal(
            *params, order=order, digits=digits, widths=grid(length, finest)
        )
        samples.append(certify(poly, *params, bits=bits))
    a, b = (p.energy() for p in samples)
    if not (a.lower > e > b.upper or a.upper < e < b.lower):
        raise UnverifiedStep("Opposite strict signs required")
    return Crossing(e, widen(samples[0], right), samples[1])


def pair(fold, energy, *, width=F(1, 10**11), **options):
    """Find both branches near a fold. Validate independently of the estimates."""
    e, width = map(_rational, (energy, width))
    if width <= 0:
        raise ValueError("Positive half width required")
    if fold.count(e) != 2:
        raise UnverifiedStep("Not in the certified two-launch range")
    d = fold.data
    a, b, c = ((t.lower + t.upper) / 2 for t in fold.samples)
    h = fold.middle - fold.launch.start
    if h != fold.launch.stop - fold.middle:
        raise ValueError("Use an equally spaced search grid")
    curvature = (a - 2 * b + c) / h**2
    delta = F(sqrt(float(2 * (e - b) / curvature)))
    mesh = grid(52, 6)
    roots = []
    unit = width / 10**6
    for sign in (-1, 1):
        # Bracket by growing the displacement away from the central proposal.
        guess = None
        lower = F(0)
        upper = delta
        for _ in range(24):
            if sign < 0 and upper >= (lower + fold.middle) / 2:
                upper = (lower + fold.middle) / 2
            val, guess = _estimate(d, fold.middle + sign * upper, guess, mesh)
            if val > e:
                break
            lower, upper = upper, 2 * upper
        else:
            raise UnverifiedStep("No numerical bracket")
        x0, x1 = lower, upper
        f0, f1 = (
            (
                b - e
                if not x0
                else _estimate(d, fold.middle + sign * x0, guess, mesh)[0] - e
            ),
            val - e,
        )
        root = x1
        for _ in range(18):
            if f0 == f1:
                break
            root = _round(x1 - f1 * (x1 - x0) / (f1 - f0), unit)
            if not lower <= root <= upper:
                root = _round((lower + upper) / 2, unit)
            if abs(root - x1) < width / 32:
                break
            v, guess = _estimate(d, fold.middle + sign * root, guess, mesh)
            if v > e:
                upper = root
            else:
                lower = root
            x0, x1, f0, f1 = x1, root, f1, v - e
        t = _round(fold.middle + sign * root, width / 8)
        roots.append(certify_crossing(d, e, t - width, t + width, **options))
    u, v = roots
    if not (u.short and not v.short and u.clock.stop < v.clock.start):
        raise UnverifiedStep("Need separated brackets in order")
    return u, v

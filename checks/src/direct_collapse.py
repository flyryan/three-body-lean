"""Direct launches at fixed time and verification of time brackets."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F

from .collapse_action import Certificate, certify, check_gram, dynamics, spatial_gram
from .collapse_trial import proposal
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


def dilation(cert):
    """Minus the incoming centered derivative of I/2."""
    x, y, z = cert.gram
    p, q, r = cert.scaled
    return (x * p + 2 * y * q + z * r) * cert.duration.reciprocal()


def parameter(cert, quantity):
    if quantity == "dilation":
        return dilation(cert)
    if quantity == "energy":
        return cert.energy()
    raise ValueError("Choose energy or dilation")


def grid(length=70, finest=5, per_level=3, coarsest=1):
    """A proposal grid with shorter steps at the prescribed endpoint."""
    if not 0 <= coarsest < finest or min(per_level, length) < 1:
        raise ValueError("Bad mesh")
    return tuple(
        F(1, 1 << i) for i in range(finest, coarsest, -1) for _ in range(per_level)
    ) + (F(1, 1 << coarsest),) * (length << coarsest)


@dataclass(frozen=True)
class DirectBracket:
    quantity: str
    target: F
    launch: Certificate
    left: I
    right: I

    @property
    def unique_direct(self):
        return self.target >= 0


def prove_bracket(
    gram,
    masses,
    gravity,
    quantity,
    target,
    left,
    right,
    *,
    order=22,
    digits=36,
    bits=256,
    widths=None,
):
    """Certify a strict intermediate-value bracket and all direct velocities therein.

    At negative targets no uniqueness is inferred by this function. There is
    at least one exact launch. The full returned box need not consist of launches.
    """
    left, right, target = map(_rational, (left, right, target))
    if not 0 < left < right:
        raise ValueError("Positive increasing time bracket required")
    if widths is None:
        widths = grid()
    props = dict(widths=widths, order=order, digits=digits)
    ends = []
    for t in (left, right):
        trial = proposal(gram, masses, gravity, t, **props)
        cert = certify(trial, gram, masses, gravity, t, bits=bits)
        ends.append(parameter(cert, quantity))
    a, b = ends
    if not (a.lower > target > b.upper or b.lower > target > a.upper):
        raise UnverifiedStep("No strict opposite signs on the two ends")
    launch = certify(trial, gram, masses, gravity, left, until=right, bits=bits)
    return DirectBracket(quantity, target, launch, a, b)


def suggest_time(
    gram,
    masses,
    gravity,
    quantity,
    target,
    t0,
    t1,
    *,
    order=17,
    length=46,
    finest=5,
    steps=10,
):
    """Untrusted secant prediction. Failures here have no physical implication."""
    target = _rational(target)
    widths = grid(length, finest)
    guess = None

    def error(t):
        nonlocal guess
        test, guess = proposal(
            gram,
            masses,
            gravity,
            t,
            widths=widths,
            order=order,
            digits=26,
            guess=guess,
            return_guess=True,
        )
        # Use only the proposal center. The proof routine independently solves
        # both neighboring problems and checks the entire time bracket.
        center = tuple(
            sum(row[::2]) - sum(row[1::2]) for row in test[0].coefficients[3:]
        )
        mock = Certificate(
            check_gram(gram),
            tuple(map(F, masses)),
            F(gravity),
            t,
            t,
            center,
            F(0),
            F(0),
            F(0),
            F(0),
            0,
            144,
        )
        val = parameter(mock, quantity)
        return (val.lower + val.upper) / 2 - target

    a, b = map(_rational, (t0, t1))
    fa, fb = error(a), error(b)
    for _ in range(steps):
        if fb == fa:
            break
        c = F(round((b - fb * (b - a) / (fb - fa)) * (10**20)), 10**20)
        if c <= 0:
            raise ArithmeticError("Unsuccessful time proposal")
        if abs(c - b) < F(1, 10**16):
            return c
        a, fa, b, fb = b, fb, c, error(c)
    return b


def solve(
    positions,
    masses,
    gravity,
    quantity,
    target,
    t0,
    t1,
    *,
    radius=F(1, 10**10),
    finest=5,
    **options,
):
    """Search near two time guesses and prove a launch for the requested scalar."""
    H = spatial_gram(positions)
    t = suggest_time(H, masses, gravity, quantity, target, t0, t1, finest=finest)
    radius = _rational(radius)
    if radius <= 0:
        raise ValueError("Use a positive duration radius")
    t = radius * round(t / radius)
    options.setdefault("widths", grid(finest=finest))
    return prove_bracket(
        H, masses, gravity, quantity, target, t - radius, t + radius, **options
    )


def continued_trial(
    gram,
    masses,
    gravity,
    duration,
    *,
    length=72,
    order=26,
    digits=42,
    finest=None,
    per_level=4,
):
    """Resolve thin triangles by continuing in the Gram matrix.

    This is a proposal strategy. Near rank loss the momentum can be very
    large even with ordinary endpoint velocities. Add an equilateral Gram
    matrix, then remove it in stages. The final test uses the exact target.
    """
    x, y, z = H = check_gram(gram)
    gravity, T = _rational(gravity), _rational(duration)
    masses = tuple(map(_rational, masses))
    if T <= 0:
        raise ValueError("Positive duration needed")
    dynamics(masses, gravity)
    size = max(x, z, x + z - 2 * y)
    thin = (x * z - y * y) / size**2
    near = min(x, z, x + z - 2 * y) / size

    def ceil_log2(a):
        k = a.numerator.bit_length() - a.denominator.bit_length()
        return k + int(F(2) ** k < a)

    if finest is None:
        time_scale = max(
            0, ceil_log2(gravity * sum(masses) * T * T) / 2 - ceil_log2(size) * 0.75
        )
        finest = max(
            5,
            int(
                5
                + time_scale
                + max(ceil_log2(1 / thin) * 0.5, ceil_log2(1 / near) * 0.75)
            ),
        )
    widths = grid(length, finest, per_level)
    shear = y/x if x>=size/4 and thin<F(1,64) else F(0)
    guess = None
    correction = size / 4
    while correction > thin * size:
        h = (x + correction, y + correction / 2, z + correction)
        _, guess = proposal(
            h,
            masses,
            gravity,
            T,
            widths=widths,
            order=12,
            digits=12,
            guess=guess,
            return_guess=True,
            shear=shear,
        )
        correction /= 4
    return proposal(
        H, masses, gravity, T, widths=widths, order=order, digits=digits, guess=guess, shear=shear
    )


def at_duration(positions, masses, gravity, duration, *, bits=256, **trial_options):
    """Find and verify a direct launch to a prescribed triple-collision time."""
    H = spatial_gram(positions)
    p = continued_trial(H, masses, gravity, duration, **trial_options)
    return certify(p, H, masses, gravity, duration, bits=bits)

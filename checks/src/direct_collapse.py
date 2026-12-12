"""The fixed-duration proposals used in the energy-curve checks."""

from fractions import Fraction as F

from .collapse_action import certify, check_gram, dynamics, spatial_gram
from .collapse_trial import proposal
from .validated_three_body import _rational


def dilation(cert):
    """Minus the incoming centered derivative of I/2."""
    x, y, z = cert.gram
    p, q, r = cert.scaled
    return (x * p + 2 * y * q + z * r) * cert.duration.reciprocal()


def grid(length=70, finest=5, per_level=3, coarsest=1):
    """A proposal grid with shorter steps at the prescribed endpoint."""
    if not 0 <= coarsest < finest or min(per_level, length) < 1:
        raise ValueError("Bad mesh")
    return tuple(
        F(1, 1 << i) for i in range(finest, coarsest, -1) for _ in range(per_level)
    ) + (F(1, 1 << coarsest),) * (length << coarsest)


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

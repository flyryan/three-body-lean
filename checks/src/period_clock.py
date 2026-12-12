"""Terminal clock bounds for a promised collapse, including negative energy.

The narrower-than-one-period criterion refers to the remaining uncertainty
in the deadline. It does not assert occurrence. See research/finite_clock.md.
"""

from dataclasses import dataclass
from fractions import Fraction as F

from .global_flow import EDGES, Data, blocks, multiply, norm2, vector_sum
from .real_bounds import pi
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational, reciprocal_sqrt


def minimum_potential(masses, gravity, bits=160):
    m = tuple(map(_rational, masses))
    G = _rational(gravity)
    if len(m) != 3 or min(*m, G) <= 0:
        raise ValueError("Need positive masses and gravity")
    W = sum(m[i] * m[j] for i, j in EDGES)
    return G * I.point(W**3 / sum(m), bits).sqrt()


def period(kappa, deficit, bits=160):
    """Enclose pi*kappa/(sqrt(2)*H**1.5) for positive rational K and H."""
    k, H = _rational(kappa), _rational(deficit)
    if min(k, H) <= 0:
        raise ValueError("Need positive kappa and deficit")
    return pi(bits) * k * reciprocal_sqrt(2 * H**3, bits)


def radius(data, y):
    """Mass radius from the edge lift, including binary times."""
    U, _, _, _, _, a, _ = blocks(y)
    m = data.masses
    e = sum(
        norm2(row).square() * m[i] * m[j] for row, (i, j) in zip(U, EDGES, strict=True)
    ) / sum(m)
    return a.square() * e.sqrt()


@dataclass(frozen=True)
class Terminal:
    """Conditional on the specified upper time and collapse promise."""

    time: I
    sample: I
    sample_radius: F
    deadline: F | None
    kappa_lower: F
    deficit: F
    period_lower: F | None
    tail_upper: F
    center_at_collision: tuple
    tail_positions: tuple


def terminal(kappa, energy_lower, clock, radius_upper, deadline=None):
    """Return the remaining-time upper bound and a lower period or None.

    The entire trajectory is assumed to have a finite triple endpoint.
    If the energy lower bound is negative, deadline must bound that endpoint.
    """
    x = _rational(radius_upper)
    kappa = _rational(kappa)
    H = max(0, -_rational(energy_lower))
    if kappa <= 0 or x <= 0:
        raise ValueError("Need a positive radius upper bound and kappa lower bound")
    if deadline is not None:
        deadline = _rational(deadline)
        if deadline <= clock.lower:
            raise ValueError("Clock contradicts the promised deadline")
    if H and deadline is None:
        raise ValueError("Negative lower energy needs a collapse deadline")
    if 4 * H * x >= kappa:
        raise UnverifiedStep("Radius too large for the last-leg test")
    # On the last leg -r_dot >= sqrt(2*(kappa-H*r)/r). Its integral
    # and the small part omitted in the delay comparison have the same bound.
    b = clock.bits
    tail = I.point(2 * x**3 / (9 * (kappa - H * x)), b).sqrt().upper
    P = None
    if H:
        P = period(kappa, H, b).lower
        if deadline - clock.lower + tail >= P:
            raise UnverifiedStep("Deadline still allows a further excursion")
    return tail, P


def last_leg(data: Data, state, *, deadline=None, nonnegative=False):
    """Use a certified state. nonnegative=True is an additional E >= 0 promise."""
    t = state[-1]
    x = radius(data, state).upper
    bits = data.bits
    k = minimum_potential(data.masses, data.gravity, bits).lower
    if k <= 0:
        raise UnverifiedStep("Resolve the positive minimum potential first")
    if nonnegative and data.energy.hi < 0:
        raise ValueError("The energy contradicts the nonnegative-energy promise")
    energy = max(F(0), data.energy.lower) if nonnegative else data.energy.lower
    deficit = max(F(0), -energy)
    stop = None if deadline is None else _rational(deadline)
    tail, P = terminal(k, energy, t, x, stop)
    hi = t.upper + tail
    if stop is not None:
        hi = min(stop, hi)
    total = I.bounds(max(F(0), t.lower), hi, bits)
    center = vector_sum((data.center, multiply(total, data.drift)))
    boxes = []
    for m in data.masses:
        R = I.point(x * x / m, bits).sqrt()
        boxes.append(tuple(z + I(-R.hi, R.hi, bits) for z in center))
    return Terminal(total, t, x, stop, k, deficit, P, tail, center, tuple(boxes))

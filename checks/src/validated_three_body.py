"""Finite-horizon enclosures of collision-free Newtonian three-body motion.

All enclosure arithmetic uses directed integer dyadics.  Floats are deliberately
not accepted as initial data.  This is an interval Taylor solver, not a claim of
an elementary formula or a continuation through collision.  See
``research/solver_notes.md`` for the certificate and its limitations.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt
from typing import Sequence


Rational = int | Fraction
PAIRS = ((0, 1), (0, 2), (1, 2))


def _rational(value: Rational) -> Fraction:
    if not isinstance(value, (int, Fraction)):
        raise TypeError("Use integers or fractions.Fraction, not floating point.")
    return Fraction(value)


def _ceil_div(numerator: int, denominator: int) -> int:
    return -((-numerator) // denominator)


@dataclass(frozen=True)
class Interval:
    """Closed interval [lo / 2**bits, hi / 2**bits]."""

    lo: int
    hi: int
    bits: int = 128

    def __post_init__(self) -> None:
        if not all(isinstance(x, int) for x in (self.lo, self.hi, self.bits)):
            raise TypeError("Dyadic endpoints and precision must be integers.")
        if self.bits < 8 or self.lo > self.hi:
            raise ValueError("Invalid interval or precision below 8 bits.")

    @classmethod
    def bounds(cls, low: Rational, high: Rational, bits: int = 128) -> Interval:
        low, high = _rational(low), _rational(high)
        if low > high:
            raise ValueError("Lower bound exceeds upper bound.")
        scale = 1 << bits
        return cls((low.numerator * scale) // low.denominator,
                   _ceil_div(high.numerator * scale, high.denominator), bits)

    @classmethod
    def point(cls, value: Rational, bits: int = 128) -> Interval:
        return cls.bounds(value, value, bits)

    @property
    def lower(self) -> Fraction:
        return Fraction(self.lo, 1 << self.bits)

    @property
    def upper(self) -> Fraction:
        return Fraction(self.hi, 1 << self.bits)

    @property
    def width(self) -> Fraction:
        return Fraction(self.hi - self.lo, 1 << self.bits)

    def contains(self, value: Rational) -> bool:
        value = _rational(value)
        return self.lower <= value <= self.upper

    def interior_contains(self, other: Interval) -> bool:
        self._check(other)
        return self.lo < other.lo and other.hi < self.hi

    def _check(self, other: Interval) -> None:
        if self.bits != other.bits:
            raise ValueError("Interval precisions do not match.")

    def __add__(self, other: Interval | Rational) -> Interval:
        if not isinstance(other, Interval):
            other = Interval.point(other, self.bits)
        self._check(other)
        return Interval(self.lo + other.lo, self.hi + other.hi, self.bits)

    __radd__ = __add__

    def __neg__(self) -> Interval:
        return Interval(-self.hi, -self.lo, self.bits)

    def __sub__(self, other: Interval | Rational) -> Interval:
        return self + (-other)

    def __rsub__(self, other: Rational) -> Interval:
        return -self + other

    def __mul__(self, other: Interval | Rational) -> Interval:
        if not isinstance(other, Interval):
            factor = _rational(other)
            a, b = self.lo * factor.numerator, self.hi * factor.numerator
            return Interval(min(a, b) // factor.denominator,
                            _ceil_div(max(a, b), factor.denominator), self.bits)
        self._check(other)
        products = (self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi)
        scale = 1 << self.bits
        return Interval(min(products) // scale,
                        _ceil_div(max(products), scale), self.bits)

    __rmul__ = __mul__

    def __truediv__(self, other: Rational) -> Interval:
        other = _rational(other)
        if not other:
            raise ZeroDivisionError("Division by zero.")
        return self * (1 / other)

    def reciprocal(self) -> Interval:
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("Reciprocal interval includes zero.")
        return Interval.bounds(1 / self.upper, 1 / self.lower, self.bits)

    def square(self) -> Interval:
        scale = 1 << self.bits
        low = 0 if self.lo <= 0 <= self.hi else min(self.lo**2, self.hi**2)
        high = max(self.lo**2, self.hi**2)
        return Interval(low // scale, _ceil_div(high, scale), self.bits)

    def sqrt(self) -> Interval:
        if self.lo < 0:
            raise ValueError("Square root requires a nonnegative interval.")
        lower_square = self.lo << self.bits
        upper_square = self.hi << self.bits
        low, high = isqrt(lower_square), isqrt(upper_square)
        if high * high < upper_square:
            high += 1
        return Interval(low, high, self.bits)


def reciprocal_sqrt(value: Rational, bits: int = 128) -> Interval:
    """Enclose 1/sqrt(value) directly, including very small positive values."""
    value = _rational(value)
    if value <= 0:
        raise ValueError("Squared separation must be strictly positive.")
    numerator = value.denominator << (2 * bits)
    denominator = value.numerator
    low = isqrt(numerator // denominator)
    high = low + (low * low * denominator != numerator)
    return Interval(low, high, bits)


@dataclass(frozen=True)
class ThreeBodySystem:
    masses: tuple[Fraction, Fraction, Fraction]
    dimension: int
    gravitational_constant: Fraction = Fraction(1)
    bits: int = 128

    def __post_init__(self) -> None:
        masses = tuple(_rational(m) for m in self.masses)
        gravity = _rational(self.gravitational_constant)
        if len(masses) != 3 or any(m <= 0 for m in masses):
            raise ValueError("Exactly three strictly positive masses are required.")
        if gravity <= 0 or self.dimension not in (2, 3):
            raise ValueError("Require G > 0 and dimension 2 or 3.")
        if not isinstance(self.bits, int) or self.bits < 8:
            raise ValueError("Precision must be an integer of at least 8 bits.")
        object.__setattr__(self, "masses", masses)
        object.__setattr__(self, "gravitational_constant", gravity)

    @property
    def cartesian_size(self) -> int:
        return 3 * self.dimension

    @property
    def state_size(self) -> int:
        return 2 * self.cartesian_size + 3

    def initial_state(self, positions: Sequence[Sequence[Rational]],
                      velocities: Sequence[Sequence[Rational]]) -> tuple[Interval, ...]:
        if any(len(rows) != 3 or any(len(row) != self.dimension for row in rows)
               for rows in (positions, velocities)):
            raise ValueError("Positions and velocities must each contain three vectors.")
        q = tuple(tuple(_rational(x) for x in row) for row in positions)
        v = tuple(tuple(_rational(x) for x in row) for row in velocities)
        result = [Interval.point(x, self.bits) for row in q + v for x in row]
        for i, j in PAIRS:
            distance2 = sum((q[i][d] - q[j][d])**2 for d in range(self.dimension))
            result.append(reciprocal_sqrt(distance2, self.bits))
        return tuple(result)

    def validate_box(self, box: Sequence[Interval]) -> None:
        if len(box) != self.state_size:
            raise ValueError("Incorrect lifted state length.")
        if any(not isinstance(x, Interval) or x.bits != self.bits for x in box):
            raise ValueError("State intervals must use the system precision.")


def _convolution(left: Sequence[Interval], right: Sequence[Interval],
                 order: int, zero: Interval) -> Interval:
    # Add the directed integer endpoints without allocating a product and
    # sum Interval for every coefficient pair. Round each product exactly
    # as Interval.__mul__ does, preserving the existing frozen certificates.
    bits, low, high = zero.bits, zero.lo, zero.hi
    for k in range(order+1):
        a, b = left[k], right[order-k]
        if a.bits != bits or b.bits != bits:
            raise ValueError("Interval precisions do not match.")
        if a.lo == a.hi == 0 or b.lo == b.hi == 0:
            continue
        p0, p1, p2, p3 = a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi
        low += min(p0, p1, p2, p3) >> bits
        high -= (-max(p0, p1, p2, p3)) >> bits
    return Interval(low, high, bits)


def taylor_coefficients(system: ThreeBodySystem, box: Sequence[Interval],
                        order: int) -> tuple[tuple[Interval, ...], ...]:
    """Enclose a_k(z) = y_z^(k)(0)/k! for every z in box, 0 <= k <= order.

    The outer tuple is indexed by power; each inner tuple is a lifted state.
    Starting this recurrence at a whole tube gives the Lagrange remainder
    coefficient, not an unproved numerical error estimate.
    """
    system.validate_box(box)
    if not isinstance(order, int) or order < 0:
        raise ValueError("Taylor order must be a nonnegative integer.")
    zero = Interval.point(0, system.bits)
    dimension, n = system.dimension, system.cartesian_size
    coefficients = [[x] for x in box]
    differences = [[[] for _ in range(dimension)] for _ in PAIRS]
    velocity_differences = [[[] for _ in range(dimension)] for _ in PAIRS]
    squares: list[list[Interval]] = [[] for _ in PAIRS]
    cubes: list[list[Interval]] = [[] for _ in PAIRS]
    dots: list[list[Interval]] = [[] for _ in PAIRS]
    for k in range(order):
        acceleration = [zero for _ in range(n)]
        reciprocal_derivatives = []
        for pair, (i, j) in enumerate(PAIRS):
            reciprocal = coefficients[2 * n + pair]
            squares[pair].append(_convolution(reciprocal, reciprocal, k, zero))
            cubes[pair].append(_convolution(squares[pair], reciprocal, k, zero))
            for d in range(dimension):
                differences[pair][d].append(
                    coefficients[i * dimension + d][k] - coefficients[j * dimension + d][k])
                velocity_differences[pair][d].append(
                    coefficients[n + i * dimension + d][k] -
                    coefficients[n + j * dimension + d][k])
            dots[pair].append(sum((
                _convolution(differences[pair][d], velocity_differences[pair][d], k, zero)
                for d in range(dimension)), zero))
            reciprocal_derivatives.append(-_convolution(cubes[pair], dots[pair], k, zero))
            for d in range(dimension):
                force = _convolution(cubes[pair], differences[pair][d], k, zero)
                acceleration[i * dimension + d] -= force * (
                    system.gravitational_constant * system.masses[j])
                acceleration[j * dimension + d] += force * (
                    system.gravitational_constant * system.masses[i])
        derivatives = [coefficients[n + d][k] for d in range(n)]
        derivatives += acceleration + reciprocal_derivatives
        for component, derivative in enumerate(derivatives):
            coefficients[component].append(derivative / (k + 1))
    return tuple(tuple(coefficients[j][k] for j in range(system.state_size))
                 for k in range(order + 1))


class UnverifiedStep(RuntimeError):
    """The requested enclosure could not be proved; no successful step is returned."""


@dataclass(frozen=True)
class StepCertificate:
    start_time: Fraction
    step_size: Fraction
    order: int
    initial_box: tuple[Interval, ...]
    tube: tuple[Interval, ...]
    picard_image: tuple[Interval, ...]
    endpoint_box: tuple[Interval, ...]
    separation_lower_bounds: tuple[Fraction, Fraction, Fraction]

    @property
    def end_time(self) -> Fraction:
        return self.start_time + self.step_size


def _inflate_hull(first: Sequence[Interval], second: Sequence[Interval]) -> tuple[Interval, ...]:
    result = []
    for a, b in zip(first, second):
        low, high = min(a.lo, b.lo), max(a.hi, b.hi)
        margin = max(16, _ceil_div(high - low, 2))
        result.append(Interval(low - margin, high + margin, a.bits))
    return tuple(result)


def _certified_tube(system: ThreeBodySystem, box: tuple[Interval, ...],
                    h: Fraction, iterations: int) -> tuple[tuple[Interval, ...], tuple[Interval, ...]]:
    time_interval = Interval.bounds(0, h, system.bits)
    field = taylor_coefficients(system, box, 1)[1]
    estimate = tuple(x + time_interval * f for x, f in zip(box, field))
    tube = _inflate_hull(box, estimate)
    for _ in range(iterations):
        if any(s.lo <= 0 for s in tube[-3:]):
            raise UnverifiedStep("Could not enclose reciprocal distances in a positive tube.")
        field = taylor_coefficients(system, tube, 1)[1]
        image = tuple(x + time_interval * f for x, f in zip(box, field))
        if all(b.interior_contains(p) for b, p in zip(tube, image)):
            return tube, image
        enlarged = _inflate_hull(tube, image)
        tube = tuple(old if old.interior_contains(new) else grown
                     for old, new, grown in zip(tube, image, enlarged))
    raise UnverifiedStep("Picard tube inclusion was not verified.")


def validated_step(system: ThreeBodySystem, box: Sequence[Interval],
                   step_size: Rational, *, order: int = 12,
                   start_time: Rational = 0, tube_iterations: int = 8) -> StepCertificate:
    """Prove one forward step for a lifted box known to contain the physical state.

    Calling this with an arbitrary box still certifies the polynomial ODE; its
    Newtonian interpretation requires s_ij = 1/|q_i-q_j| on the physical states.
    ``integrate`` constructs that initial enclosure from rational input.
    """
    h, time = _rational(step_size), _rational(start_time)
    if h <= 0 or not isinstance(order, int) or order < 1:
        raise ValueError("Require positive step size and positive integer order.")
    if not isinstance(tube_iterations, int) or tube_iterations < 1:
        raise ValueError("Require at least one tube iteration.")
    system.validate_box(box)
    box = tuple(box)
    tube, image = _certified_tube(system, box, h, tube_iterations)
    coefficients = taylor_coefficients(system, box, order)
    remainder = taylor_coefficients(system, tube, order + 1)[order + 1]
    endpoint = []
    for component in range(system.state_size):
        polynomial = coefficients[order][component]
        for k in range(order - 1, -1, -1):
            polynomial = polynomial * h + coefficients[k][component]
        enclosed = polynomial + remainder[component] * (h ** (order + 1))
        # Both bounds are independently proved, so their intersection is valid.
        low, high = max(enclosed.lo, tube[component].lo), min(enclosed.hi, tube[component].hi)
        if low > high:
            raise UnverifiedStep("Inconsistent endpoint and tube bounds.")
        endpoint.append(Interval(low, high, system.bits))
    separations = tuple(1 / s.upper for s in tube[-3:])
    return StepCertificate(time, h, order, box, tube, image, tuple(endpoint), separations)


@dataclass(frozen=True)
class Trajectory:
    system: ThreeBodySystem
    times: tuple[Fraction, ...]
    boxes: tuple[tuple[Interval, ...], ...]
    steps: tuple[StepCertificate, ...]

    @property
    def minimum_separation(self) -> Fraction:
        if not self.steps:
            return min(1 / s.upper for s in self.boxes[0][-3:])
        return min(bound for step in self.steps for bound in step.separation_lower_bounds)


def integrate(positions: Sequence[Sequence[Rational]],
              velocities: Sequence[Sequence[Rational]],
              end_time: Rational, *, masses: Sequence[Rational] = (1, 1, 1),
              gravitational_constant: Rational = 1, step_size: Rational = Fraction(1, 100),
              order: int = 12, bits: int = 128, max_halvings: int = 20,
              max_steps: int = 10000) -> Trajectory:
    """Enclose every endpoint and every inter-step segment on [0,end_time].

    Rejected steps are retried at half the rational step size. Exhausting either
    bound raises UnverifiedStep instead of returning an uncertified trajectory.
    These enclosures need not stay narrow over long chaotic time intervals.
    """
    target, nominal_h = _rational(end_time), _rational(step_size)
    if target < 0 or nominal_h <= 0:
        raise ValueError("Require end_time >= 0 and step_size > 0.")
    if not isinstance(order, int) or order < 1:
        raise ValueError("Taylor order must be a positive integer.")
    if not isinstance(max_halvings, int) or max_halvings < 0:
        raise ValueError("max_halvings must be a nonnegative integer.")
    if not isinstance(max_steps, int) or max_steps < 1:
        raise ValueError("max_steps must be a positive integer.")
    if len(positions) != 3:
        raise ValueError("Exactly three position vectors are required.")
    system = ThreeBodySystem(tuple(masses), len(positions[0]), _rational(gravitational_constant), bits)
    box = system.initial_state(positions, velocities)
    times, boxes, steps = [Fraction(0)], [box], []
    while times[-1] < target:
        if len(steps) >= max_steps:
            raise UnverifiedStep("Maximum number of certified steps exceeded.")
        h = min(nominal_h, target - times[-1])
        last_error = None
        for _ in range(max_halvings + 1):
            try:
                certificate = validated_step(system, box, h, order=order, start_time=times[-1])
                break
            except UnverifiedStep as error:
                last_error = error
                h /= 2
        else:
            raise UnverifiedStep(
                f"Unable to certify a step from t={times[-1]} after {max_halvings} halvings: {last_error}")
        steps.append(certificate)
        times.append(certificate.end_time)
        box = certificate.endpoint_box
        boxes.append(box)
    return Trajectory(system, tuple(times), tuple(boxes), tuple(steps))

#!/usr/bin/env python3
"""Reproduce an exact spatial binary collision from ordinary Cartesian input.

Used by verify_prediction.py and the binary example in src.predict.

The seed fixes the example's exact collision time. The automatic solver sees
only an ordinary Cartesian oracle, masses, gravity, and a rational target.
"""

from __future__ import annotations

from fractions import Fraction as F
from functools import cached_property, lru_cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.spatial_regularized import (  # noqa: E402
    collision_initial_state,
    project_position,
    reconstruct_cartesian,
    spatial_coefficients,
    spatial_step,
)
from src.validated_three_body import Interval, UnverifiedStep  # noqa: E402

MASSES = (1, 2, 4)
GRAVITY = 2
ENERGY = F(1, 5)
Y = (3, 0, 4)
NU = F((MASSES[0] + MASSES[1]) * MASSES[2], sum(MASSES))
MOMENTUM = (NU, 2 * NU, F(0))
DIRECTION = (1, 1, 1, 0)
COLLISION_TIME = F(1, 4096)
BRANCH_LENGTH = F(1, 8)
TOLERANCE = F(1, 10**9)


def require(condition, message):
    if not condition:
        raise ValueError("Spatial benchmark verification failed: " + message)


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b))


def collision_direction():
    a, b, c, d = DIRECTION
    length_squared = dot(DIRECTION, DIRECTION)
    return tuple(F(value, length_squared) for value in
                 (2 * (a * c + b * d), 2 * (b * c - a * d), a * a + b * b - c * c - d * d))


def interval_json(value):
    return {"bits": value.bits, "lo": str(value.lo), "hi": str(value.hi)}


def cartesian_json(rows):
    return [[interval_json(value) for value in row] for row in rows]


def overlap(left, right):
    return max(left.lower, right.lower) <= min(left.upper, right.upper)


class TaylorSegment:
    def __init__(self, system, step):
        self.system = system
        self.step = step
        self.left = min(step.start_time, step.end_time)
        self.right = max(step.start_time, step.end_time)

    @cached_property
    def polynomial(self):
        return spatial_coefficients(self.system, self.step.initial_box, self.step.order)

    @cached_property
    def remainder(self):
        return spatial_coefficients(self.system, self.step.tube, self.step.order + 1)[-1]

    def enclose(self, left, right):
        """Evaluate the certified Taylor model on a closed fictitious-time interval."""
        require(self.left <= left <= right <= self.right, "Taylor evaluation domain")
        offset = Interval.bounds(left - self.step.start_time, right - self.step.start_time, self.system.bits)
        result = []
        for component, remainder in enumerate(self.remainder):
            value = remainder
            for coefficient in reversed(self.polynomial):
                value = value * offset + coefficient[component]
            tube = self.step.tube[component]
            result.append(Interval(max(value.lo, tube.lo), min(value.hi, tube.hi), value.bits))
        return tuple(result)


class SeedBranch:
    def __init__(self, system, initial, direction, order, nominal_step):
        self.system = system
        self.initial = initial
        self.segments = []
        end_time = direction * BRANCH_LENGTH
        time, state = F(0), initial
        while time != end_time:
            size = direction * min(nominal_step, abs(end_time - time))
            while True:
                try:
                    step = spatial_step(system, state, size, order=order, start_time=time)
                    if step.tube[4].lo > 0:
                        break
                except UnverifiedStep:
                    pass
                size /= 2
                if abs(size) < nominal_step / 64:
                    raise UnverifiedStep("Cannot certify the seed branch or its positive first KS speed.")
            require(all(bound > 0 for bound in step.third_separation_lower_bounds), "seed exterior separation")
            self.segments.append(TaylorSegment(system, step))
            time, state = step.end_time, step.endpoint_box
        self.left, self.right = sorted((F(0), end_time))

    def enclose(self, left, right):
        require(self.left <= left <= right <= self.right, "seed branch evaluation domain")
        if left == right == 0:
            return self.initial
        pieces = []
        for segment in self.segments:
            clipped_left, clipped_right = max(left, segment.left), min(right, segment.right)
            if clipped_left <= clipped_right:
                pieces.append(segment.enclose(clipped_left, clipped_right))
        return tuple(Interval(min(x.lo for x in values), max(x.hi for x in values), self.system.bits)
                     for values in zip(*pieces))

    def at_physical_time(self, target, tau_resolution):
        """Invert the monotone clock using strict interval comparisons."""
        left, right = self.left, self.right
        before, after = self.enclose(left, left)[-1], self.enclose(right, right)[-1]
        if not before.upper < target < after.lower:
            raise UnverifiedStep("Seed clock endpoints did not establish a strict bracket.")
        while right - left > tau_resolution:
            previous = left, right
            width = right - left
            # A dyadic midpoint could equal the exact root. Off-center probes
            # still contract the bracket when its sign cannot be determined.
            for point in (left + width / 2, left + width / 4, right - width / 4):
                clock = self.enclose(point, point)[-1]
                if clock.upper < target:
                    left, before = point, clock
                    break
                if clock.lower > target:
                    right, after = point, clock
                    break
            if (left, right) == previous:
                raise UnverifiedStep("Seed clock inversion needs a tighter Taylor enclosure.")
        return (left, right), (before, after), self.enclose(left, right)


@lru_cache(maxsize=8)
def seed_branch(direction, bits, order, nominal_step):
    system, initial = collision_initial_state(
        DIRECTION, Y, MOMENTUM, ENERGY, masses=MASSES, gravitational_constant=GRAVITY, bits=bits,
    )
    return SeedBranch(system, initial, direction, order, nominal_step)


@lru_cache(maxsize=8)
def ordinary_seed_state(time, accuracy_bits):
    """Refine the seeded Cartesian state to widths at most 2**-accuracy_bits."""
    require(time != 0, "ordinary reference time")
    goal = F(1, 1 << accuracy_bits)
    direction = -1 if time < 0 else 1
    refinement = 0
    while True:
        bits = max(96, accuracy_bits + 40) + 12 * refinement
        order = max(18, (accuracy_bits + 28) // 4) + 4 * refinement
        # Smaller steps make the Taylor remainder converge even if a clock
        # query needs to go beyond the useful order at the original step size.
        step_size = F(1, 16 * 2**(refinement // 2))
        try:
            branch = seed_branch(direction, bits, order, step_size)
            bracket, clocks, box = branch.at_physical_time(time, goal / (1 << (13 + refinement)))
            state = reconstruct_cartesian(branch.system, box)
            if max(value.width for row in state.positions + state.velocities for value in row) <= goal:
                return branch, bracket, clocks, state
        except UnverifiedStep:
            pass
        refinement += 1


@lru_cache(maxsize=8)
def initial_oracle(bits):
    _, _, _, state = ordinary_seed_state(-COLLISION_TIME, max(32, bits // 2))
    return tuple(tuple(tuple(Interval.bounds(value.lower, value.upper, bits) for value in row)
                       for row in rows) for rows in (state.positions, state.velocities))

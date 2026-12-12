"""A high-level, all-pairs solver with automatic refinement.

Forward or backward time is allowed. Positions have to be evaluated strictly
inside the maximal physical interval, including both sides of any binary.
Use promised_collapse separately for the closed triple endpoint, conditional on
a proof of occurrence. No input condition permits turnover at a triple event.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F

from . import global_flow as gf
from . import global_taylor as gt
from .global_events import minima
from .period_clock import last_leg
from .validated_three_body import Interval, UnverifiedStep, _rational


@dataclass(frozen=True)
class Plan:
    bits: int
    degree: int
    width: F
    pieces: int
    length: int
    guard_bits: int = 18

    def __post_init__(self):
        if any(
            type(x) is not int
            for x in (self.bits, self.degree, self.pieces, self.length, self.guard_bits)
        ):
            raise ValueError("Use integer plan parameters")
        if not (
            32 <= self.bits <= 65536
            and 1 <= self.degree <= 2048
            and 1 <= self.pieces <= 256
            and self.length > 0
            and 0 <= self.guard_bits <= self.bits
            and _rational(self.width) > 0
        ):
            raise ValueError("Invalid plan")

    @property
    def budget(self):
        return (self.length / _rational(self.width)).__ceil__()


def plans(tolerance):
    """Heuristics. Each successful run has its own rigorous residual check."""
    tol = _rational(tolerance)
    if tol <= 0:
        raise ValueError("Tolerance must be positive")
    requested = max(0, tol.denominator.bit_length() - tol.numerator.bit_length() + 1)
    for i in range(10):
        bits = 96 + max(128, 2 * requested)
        bits += 96 * i
        # Small steps for the easy local cases, then longer, higher orders.
        degree = min(1536, 36 + requested // 2 + 26 * i)
        width = F(1, 4) if i == 0 else F(1, 2) if i <= 3 else F(1, 1 << (i - 2))
        length = 24 if i == 0 else 96 * 2 ** ((i - 1) // 2)
        yield Plan(bits, degree, width, 2, length)


@dataclass(frozen=True)
class Trace:
    data: gf.Data
    steps: tuple
    plan: Plan

    @property
    def clock(self):
        return self.steps[-1].clock(1) if self.steps else self.data.state[-1]

    def state(self, t):
        t = _rational(t)
        if not t:
            return self.data.state
        return gt.at_time(self.steps, t, rounds=self.plan.bits // 2)

    def positions(self, t):
        return self.data.positions(self.state(t))

    def clamped_positions(self, t, terminal):
        """Enclose positions at min(t,T) on this promised-collapse trace.

        Use only the terminal result returned alongside this trace. Covers the
        uncertainty of the sample itself, including a moving center of mass.
        """
        t = _rational(t)
        if (
            not self.steps
            or self.steps[0].width <= 0
            or self.clock != terminal.sample
            or t < 0
        ):
            raise ValueError("Need a matching forward trace and nonnegative time")
        if t >= terminal.time.upper:
            return (terminal.center_at_collision,) * 3
        if t >= terminal.sample.upper:
            return terminal.tail_positions
        if t <= terminal.sample.lower or not t:
            return self.positions(t)
        # t might already be in the final tube. Hull it with every possible
        # regular-prefix position after t, using only strict exclusions.
        groups = [terminal.tail_positions]
        for step in self.steps:
            if step.clock(1).upper < t:
                continue
            l, r = F(0), F(1)
            for _ in range(self.plan.bits // 2):
                mid = (l + r) / 2
                if step.clock(mid).upper < t:
                    l = mid
                else:
                    r = mid
            groups.append(self.data.positions(step.box(l, 1)))
        return tuple(
            tuple(
                Interval(min(x.lo for x in col), max(x.hi for x in col), self.plan.bits)
                for col in zip(*rows, strict=True)
            )
            for rows in zip(*groups, strict=True)
        )

    def velocities(self, t):
        """Only available when all three ordinary gaps are proved positive."""
        return self.data.velocities(self.state(t))

    def analytic_clock(self, **options):
        """Certify the additional analytic readings of (AE2) or (AE10)."""
        from .analytic_clock import trace

        return trace(self.data, self.steps, **options)

    def radius_record(self, t, **options):
        """Enclose the running mass-radius minimum through physical time t."""
        from .closest_triple import on_prefix

        return on_prefix(self.data, self.steps, t, **options)

    def encounters(self, horizon, cutoff, **options):
        """An optional additional certificate, requiring strict event margins."""
        if not self.steps or self.steps[0].width <= 0:
            raise ValueError("Need a positive-time trace")
        return minima(self.data, self.steps, horizon, cutoff, **options)


def _prepare(q, v, m, G, initial, plan):
    if initial is not None:
        if q is not None or v is not None:
            raise ValueError("Choose explicit data or a refining oracle")
        q, v = initial(plan.bits)
    if q is None or v is None:
        raise ValueError("Missing initial conditions")
    return gf.prepare(q, v, m, G, bits=plan.bits)


def _segments(data, plan, sign):
    """Yield consecutive verified prefixes. Never jump over a failed step."""
    steps = []
    y = data.state
    h = sign * plan.width
    yield Trace(data, (), plan)
    left = plan.budget
    while left:
        n = min(left, 8)
        while True:
            try:
                block = gt.integrate(
                    data,
                    h,
                    n,
                    plan.degree,
                    pieces=plan.pieces,
                    guard_bits=plan.guard_bits,
                    state=y,
                )
                break
            except UnverifiedStep:
                if n == 1:
                    raise
                n = (n + 1) // 2
        left -= n
        steps.extend(block)
        y = block[-1].endpoint()
        yield Trace(data, tuple(steps), plan)


def _refine(q, v, m, G, initial, tolerance, schedule, rounds, run):
    if type(rounds) is not int or rounds < 1:
        raise ValueError("Need a positive round limit")
    tol = _rational(tolerance)
    if tol <= 0:
        raise ValueError("Tolerance must be positive")
    last = "empty schedule"
    for i, plan in enumerate(plans(tol) if schedule is None else schedule):
        if i >= rounds:
            break
        try:
            data = _prepare(q, v, m, G, initial, plan)
        except (ValueError, ZeroDivisionError) as exc:
            if initial is None:
                raise
            last = str(exc)
            continue
        try:
            return run(data, plan, tol)
        except (UnverifiedStep, ZeroDivisionError) as exc:
            last = str(exc)
    raise UnverifiedStep(f"Finite refinement budget exhausted. Last test: {last}")


def solve(
    positions,
    velocities,
    times,
    *,
    masses=(1, 1, 1),
    gravity=1,
    tolerance=F(1, 10**10),
    initial=None,
    schedule=None,
    rounds=4,
):
    """Return trace and position boxes at the specified rational times.

    All times in one call have one sign (zero allowed). Supply integer or
    Fraction data or an initial(bits) callback returning q,v as interval rows.
    This bounded planner raises UnverifiedStep if it cannot prove the result.
    """
    times = tuple(map(_rational, times))
    if not times or min(times) < 0 < max(times):
        raise ValueError("Only one direction per call")
    sign = -1 if min(times) < 0 else 1
    end = max(abs(x) for x in times)

    def run(data, plan, tol):
        for tr in _segments(data, plan, sign):
            if end and (tr.clock * sign).lower < end:
                continue
            out = tuple(tr.positions(t) for t in times)
            if max(z.width for point in out for z in gf.flatten(point)) <= tol:
                return tr, out
            raise UnverifiedStep("Position boxes are too wide")
        raise UnverifiedStep("Requested physical time not reached")

    return _refine(
        positions,
        velocities,
        masses,
        gravity,
        initial,
        tolerance,
        schedule,
        rounds,
        run,
    )


def promised_collapse(
    positions,
    velocities,
    *,
    deadline=None,
    nonnegative=False,
    masses=(1, 1, 1),
    gravity=1,
    tolerance=F(1, 10**10),
    position_tolerance=None,
    initial=None,
    schedule=None,
    rounds=4,
):
    """Conditional on a future triple collapse, return a time and terminal tube.

    The supplied deadline, if any, must be an actual upper bound on the
    first triple collapse time. It need not be tight. The verified runtime
    criterion is that the portion still left be sufficiently short.
    At negative energy a loose deadline may give no certificate at all.
    Without a deadline the input enclosure must itself prove E>=0, or
    nonnegative=True must be supplied as an independent promise.
    """
    pos = None if position_tolerance is None else _rational(position_tolerance)
    if pos is not None and pos <= 0:
        raise ValueError("Position tolerance must be positive")
    if deadline is not None and _rational(deadline) <= 0:
        raise ValueError("Use a positive deadline")
    if type(nonnegative) is not bool:
        raise TypeError("nonnegative is a boolean promise")

    def run(data, plan, tol):
        if any(not x.contains(0) for x in data.angular_momentum()):
            raise ValueError("Nonzero angular momentum rules out a triple collision")
        if nonnegative and data.energy.hi < 0:
            raise ValueError("Negative energy contradicts the stated promise")
        if not nonnegative and deadline is None and data.energy.lo < 0:
            raise UnverifiedStep(
                "Provide a deadline when nonnegative energy is unresolved"
            )
        for trace in _segments(data, plan, 1):
            if not trace.steps:
                continue
            for j, step in enumerate(trace.steps[-8:]):
                if deadline is not None and step.clock(1).lower >= deadline:
                    raise ValueError(
                        "Orbit survives to or beyond the proposed deadline"
                    )
                try:
                    T = last_leg(
                        data,
                        step.endpoint(),
                        deadline=deadline,
                        nonnegative=nonnegative,
                    )
                except UnverifiedStep:
                    continue
                if T.time.width > tol:
                    continue
                if (
                    pos is not None
                    and max(z.width for z in gf.flatten(T.tail_positions)) > pos
                ):
                    continue
                k = max(0, len(trace.steps) - 8) + j + 1
                return Trace(data, trace.steps[:k], plan), T
        raise UnverifiedStep("No sufficiently small terminal sample yet")

    return _refine(
        positions,
        velocities,
        masses,
        gravity,
        initial,
        tolerance,
        schedule,
        rounds,
        run,
    )


def solve_parameter(
    positions,
    velocities,
    readings,
    *,
    masses=(1, 1, 1),
    gravity=1,
    tolerance=F(1, 10**10),
    initial=None,
    schedule=None,
    rounds=4,
    normalized=True,
    intrinsic=False,
):
    """Enclose physical time and positions at arbitrary finite xi readings.

    The default is the normalized AE10 scale. This finite implementation
    accumulates all Taylor cells, so it can exhaust its budget. There is no
    lifetime or spin promise. Readings in one call must have a common sign.
    """
    readings = tuple(map(_rational, readings))
    if not readings or min(readings) < 0 < max(readings):
        raise ValueError("Only one direction per call")
    sign = -1 if min(readings) < 0 else 1
    end = max(abs(x) for x in readings)

    def run(data, plan, tol):
        wanted = max(1, tol.denominator.bit_length() - tol.numerator.bit_length() + 1)
        next_count = 1
        for tr in _segments(data, plan, sign):
            count = len(tr.steps)
            if not count or (count < next_count and count < plan.budget):
                continue
            next_count = 2 * count
            path = tr.analytic_clock(
                order=max(18, wanted // 3 + 12),
                accuracy=wanted + 16,
                normalized=normalized,
                intrinsic=intrinsic,
            )
            if (sign * path.at_index(count).xi).lower < end:
                continue
            out = tuple(
                path.parameter(x, rounds=plan.bits // 2) if x else path.at_index(0)
                for x in readings
            )
            if all(
                p.time.width <= tol
                and all(c.width <= tol for c in gf.flatten(p.positions))
                for p in out
            ):
                return path, out
            raise UnverifiedStep("Time or position readout is too wide")
        raise UnverifiedStep("Requested parameter not reached")

    return _refine(
        positions,
        velocities,
        masses,
        gravity,
        initial,
        tolerance,
        schedule,
        rounds,
        run,
    )


def closest_approach(
    positions,
    velocities,
    *,
    masses=(1, 1, 1),
    gravity=1,
    tolerance=F(1, 10**10),
    relative=False,
    initial=None,
    schedule=None,
    rounds=4,
):
    """First size minimum. Inspect result.global_minimum for all-time scope.

    Relative radius tolerance requires a proved positive minimum. An interval
    including zero can approximate a true endpoint without proving that it
    is a collision. Time tolerance is always absolute.
    """
    from .closest_triple import approach

    def run(data, plan, tol):
        return approach(
            data,
            radius_tol=tol,
            time_tol=tol,
            relative=relative,
            step=plan.width,
            order=plan.degree,
            pieces=plan.pieces,
            guard_bits=plan.guard_bits,
            max_steps=plan.budget,
        )

    return _refine(
        positions,
        velocities,
        masses,
        gravity,
        initial,
        tolerance,
        schedule,
        rounds,
        run,
    )

"""Validated first mass-radius minimum by virial tests in the global lift.

The infimum at total collision is included. No finite precision threshold
is used to declare equality with zero. For nonnegative energy the first
minimum is the all-future minimum, including an outward start at time zero.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F

from . import global_flow as gf
from . import global_taylor as gt
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


@dataclass(frozen=True)
class RadiusModel:
    data: gf.Data
    weights: tuple
    factors: tuple
    kappa: I

    @classmethod
    def build(cls, data):
        masses = data.masses
        total = sum(masses)
        w = tuple(masses[i] * masses[j] for i, j in gf.EDGES)

        def rt(x):
            return I.point(x, data.bits).sqrt()

        return cls(
            data,
            tuple(x / total for x in w),
            tuple(rt(2 * data.cstar / b) for b in data.alpha),
            data.gravity * rt(sum(w) ** 3 / total),
        )

    def observe(self, state):
        """R=sqrt(I), D=I'/2, and t. All are regular through a binary."""
        _U, _V, h, _, _, a, t = gf.blocks(state)
        if h.lo <= 0:
            raise UnverifiedStep("Unresolved momentum normalization")
        R = self.radius(state)
        D = a * self.scaled_dilation(state) * h.reciprocal()
        return R, D, t

    def radius(self, state):
        U = gf.blocks(state)[0]
        rho = tuple(sum(z.square() for z in u) for u in U)
        return (
            state[-2].square()
            * sum(w * r.square() for w, r in zip(self.weights, rho)).sqrt()
        )

    def scaled_dilation(self, state):
        U, V = gf.blocks(state)[:2]
        return sum(c * gf.dot(u, v) for u, v, c in zip(U, V, self.factors))


@dataclass(frozen=True)
class Closest:
    radius: I
    time: I
    energy: I
    steps: tuple
    parameter: F
    state: tuple
    tests: int
    data: gf.Data

    def clamped_positions(self, time=None, *, rounds=None):
        """Enclose the three actual positions at min(time,t*), or t*.

        Works at exact total collision and when a binary occurs at the
        turn. The enclosure is returned with its achieved width. Passing
        the turn does not ask for a continuation from a triple collision.
        """
        t = None if time is None else _rational(time)
        if t is not None and t < 0:
            raise ValueError("Use nonnegative times")
        d = self.data
        if rounds is None:
            rounds = d.bits // 2
        if type(rounds) is not int or rounds < 0:
            raise ValueError("Invalid depth")
        if t == 0:
            return d.positions(d.state)
        model = RadiusModel.build(d)
        R, D, s = model.observe(self.state)
        samples = []
        if t is None or t >= min(s.lower, self.time.lower):
            delta = max(s.upper - self.time.lower, self.time.upper - s.lower)
            # Integral of squared speed on the intervening arc is bounded
            # by 2 |D(s)| + 2 E_- delta, using D'=2E+U. Only the sign of D
            # at a total-collision limit is needed.
            work = 2 * max(-D.lower, D.upper) + 2 * max(0, -d.energy.lower) * delta
            norm = I.point(work * delta, d.bits).sqrt().upper
            now = (
                self.time
                if t is None
                else I.bounds(min(t, self.time.lower), min(t, self.time.upper), d.bits)
            )
            stop = t is None or t >= self.time.upper
            size = self.radius.upper if stop else max(self.radius.upper, R.upper)
            position = d.positions(self.state)
            center = gf.vector_sum((d.center, gf.multiply(now, d.drift)))
            rows = []
            for m, q in zip(d.masses, position):
                root = I.point(m, d.bits).sqrt().lower
                if root <= 0:
                    raise UnverifiedStep("Mass unresolved")
                row = []
                for x, a, v in zip(q, center, d.drift):
                    y = x + (now - s) * v
                    row.append(
                        I.bounds(
                            max(y.lower - norm / root, a.lower - size / root),
                            min(y.upper + norm / root, a.upper + size / root),
                            d.bits,
                        )
                    )
                rows.append(tuple(row))
            samples.append(tuple(rows))
        if t is not None and t < min(s.upper, self.time.upper):
            # For trajectories on which t precedes both the sample and
            # the minimum, retain every possible preimage of t. Other
            # trajectories already have the terminal enclosure above.
            for j, step in enumerate(self.steps):
                last = min(F(1), self.parameter / step.width - j)
                if last <= 0:
                    break
                if step.clock(0).lower > t or step.clock(last).upper < t:
                    continue
                lo, b = F(0), last
                for _ in range(rounds):
                    mid = (lo + b) / 2
                    if step.clock(mid).upper < t:
                        lo = mid
                    else:
                        b = mid
                a, hi = F(0), last
                for _ in range(rounds):
                    mid = (a + hi) / 2
                    if step.clock(mid).lower > t:
                        hi = mid
                    else:
                        a = mid
                y = step.box(lo, hi)
                samples.append(d.positions((*y[:-1], I.point(t, d.bits))))
        if not samples:
            raise UnverifiedStep("No possible position block")
        return tuple(
            tuple(
                I(min(x.lo for x in col), max(x.hi for x in col), d.bits)
                for col in zip(*group, strict=True)
            )
            for group in zip(*samples, strict=True)
        )

    @property
    def global_minimum(self):
        """True if the energy enclosure alone proves all-future scope."""
        return self.energy.lo >= 0

    @property
    def excludes_collapse(self):
        return self.global_minimum and self.radius.lo > 0


def from_sample(model, state, upper_radius, *, initial=False):
    """Enclose the first minimum on a prefix with proved R<=upper_radius.

    Caller must supply a valid prefix upper bound and a state on it. The
    condition checked here also holds from a negative-D sample until
    the first minimum, since R cannot increase on that remaining leg.
    """
    R, D, t = model.observe(state)
    b = model.data.bits
    A = model.kappa.lower + 2 * min(0, model.data.energy.lower) * upper_radius
    if A <= 0:
        raise UnverifiedStep("No strict virial margin on the prefix")
    if initial and D.lo >= 0:
        return R, I.point(0, b)
    half_loss = max(-D.lower, D.upper) ** 2 / (2 * A)
    r = I.bounds(max(0, R.lower - half_loss), R.upper, b)
    # From the minimum to this sample on the increasing part R<=R(sample).
    back = 0 if initial else max(0, D.upper) * R.upper / A
    ahead = max(0, -D.lower) * R.upper / A
    if ahead:
        ahead = min(ahead, I.point(R.upper**3 / A, b).sqrt().upper)
    clock = I.bounds(max(0, t.lower - back), t.upper + ahead, b)
    return r, clock


def approach(
    data,
    *,
    radius_tol=F(1, 1 << 28),
    time_tol=None,
    relative=False,
    step=F(1, 2),
    order=40,
    pieces=2,
    guard_bits=20,
    max_steps=512,
    batch=32,
    signed_order=None,
    block=None,
    rounds=None,
    tighten_time=False,
):
    """Enclose minimum size and its physical time for Cartesian data in a lift.

    Supply a global_flow.prepare result. Tolerances are absolute except that
    relative=True demands a *positive* minimum with relative radius tolerance.
    In particular exact collapse cannot pass the relative test. At negative
    energy only a first descent (with checked virial margin) is attempted.
    The mesh, precision and step count are resource limits. On failure no
    classification is made.
    """
    step, radius_tol = map(_rational, (step, radius_tol))
    time_tol = radius_tol if time_tol is None else _rational(time_tol)
    if rounds is None:
        rounds = data.bits
    if min(step, radius_tol, time_tol, max_steps, batch, rounds) <= 0:
        raise ValueError("Positive step, tolerances and resource limits required")
    if signed_order is not None and pieces != 1:
        raise ValueError("Signed mode needs pieces=1")
    if signed_order is None and block is not None:
        raise ValueError("block requires signed mode")
    model = RadiusModel.build(data)
    nodes, outputs = gf.graph(data.coeff, data.C)
    chain = []
    y = data.state
    R0, D0, _ = model.observe(y)
    upper = R0.upper
    tests = 0

    elapsed = y[-1]
    bounds = None

    def meet(a, b):
        return I(max(a.lo, b.lo), min(a.hi, b.hi), a.bits)

    def test(s, Y):
        nonlocal tests, bounds
        tests += 1
        r, t = from_sample(model, Y, upper, initial=not chain)
        if bounds is not None:
            r, t = meet(bounds[0], r), meet(bounds[1], t)
        bounds = r, t
        limit = radius_tol * r.lower if relative else radius_tol
        if (not relative or r.lo > 0) and r.width <= limit and t.width <= time_tol:
            return Closest(r, t, data.energy, tuple(chain), s, Y, tests, data)
        return None

    result = test(0, y)
    if result is not None:
        return result
    if D0.hi >= 0:
        raise UnverifiedStep("Initial value or derivative needs more precision")

    while len(chain) < max_steps:
        count = min(batch, max_steps - len(chain))
        while True:
            try:
                group = gt.integrate_graph(
                    nodes,
                    outputs,
                    y,
                    step,
                    count,
                    order,
                    pieces=pieces,
                    guard_bits=guard_bits,
                    signed_order=signed_order,
                    block=block,
                )
                break
            except UnverifiedStep:
                if count <= 1:
                    raise
                count = (count + 1) // 2
        for cell in group:
            chain.append(cell)
            y = cell.endpoint()
            if tighten_time:
                from .analytic_clock import physical_clock_step

                read_clock = physical_clock_step(data, cell, elapsed)
                elapsed = read_clock(1)
                y = (*y[:-1], elapsed)
            # For E>=0 and D>0 at the test, R on the increasing part
            # to that endpoint is no larger than R at that endpoint.
            R, D, _ = model.observe(y)
            if data.energy.lo < 0:
                # Only the radius is needed here. h may wrap in a full cell.
                full = model.radius(cell.box())
                upper = max(upper, full.upper)
            else:
                upper = max(upper, R.upper)
            result = test(len(chain) * step, y)
            if result is not None:
                return result
            if D.hi < 0:
                continue
            if D.lo <= 0:
                raise UnverifiedStep("Indeterminate turn at cell end")
            a, b = F(0), F(1)
            for _ in range(rounds):
                m = (a + b) / 2
                sample = cell.box(m, m)
                if tighten_time:
                    sample = (*sample[:-1], read_clock(m))
                result = test((len(chain) - 1 + m) * step, sample)
                if result is not None:
                    return result
                _, deriv, _ = model.observe(sample)
                if deriv.hi < 0:
                    a = m
                elif deriv.lo > 0:
                    b = m
                else:
                    raise UnverifiedStep("Indeterminate turn inside cell")
            raise UnverifiedStep("Bisection budget exhausted")
    raise UnverifiedStep("No certified closest approach within the step budget")


@dataclass(frozen=True)
class Record:
    """AG1 on a requested physical horizon. A tail may include a true collapse."""

    time: F
    minimum: I
    weighted: tuple
    positions: tuple | None
    steps: tuple
    visits: int

    @property
    def has_full_prefix(self):
        return self.positions is not None


def _upper(x, bits):
    return I.point(x, bits).sqrt().upper


def _weighted_bound(model, delta, length):
    """Return upper bound for m R(H), given an earlier sample R<=delta.

    Use a threshold b=c*m, where c is a positive lower bound on
    1/(7*sqrt(sum m_i m_j/M)). The diameter is then at least 7b.
    Each term of m times the ensuing radial speed bound is increasing in m.
    """
    data = model.data
    masses = data.masses
    total = sum(masses)
    b = delta / (7 * _upper(sum(model.weights), data.bits))
    mu = tuple(1 / x for x in data.alpha)
    nu = tuple(x * (total - x) / total for x in masses)
    potential = sum(model.weights) * total * data.gravity
    K = max(0, data.energy.upper) + potential / b
    speeds = data.velocities(data.state)
    initial = max(
        sum((v - a).square().upper for v, a in zip(row, data.drift))
        * (total / (total - m)) ** 2
        for m, row in zip(masses, speeds)
    )
    outer2 = max(2 * K / min(nu), 4 * data.gravity * total / b, initial)
    inner2 = 2 * max(mu) * (K * b * b + data.cstar * b)
    rate = max(
        delta * _upper(2 * K, data.bits),
        _upper(inner2, data.bits) + delta * 3 * _upper(max(nu) * outer2, data.bits) / 2,
    )
    return delta * delta + length * rate


def _small_tail(model, end, sample, chain, tol):
    R = model.radius(sample)
    clock = sample[-1]
    if R.upper > tol or clock.upper > end or not R.hi:
        return None
    d = model.data
    bound = _weighted_bound(model, R.upper, end - clock.lower)
    box = I.bounds(-bound, bound, d.bits)
    if box.width > tol:
        return None
    # Z uses mass-normalized centered Cartesian rows sqrt(m_i)*(q_i-C).
    return Record(end, I(0, R.hi, d.bits), ((box,) * 3,) * 3, None, tuple(chain), 0)


def on_prefix(
    data, steps, end, *, tolerance=F(1, 1 << 30), max_cells=20000, max_depth=160
):
    """Bound AG1 by stationary tests on an existing verified forward chain."""
    from .analytic_clock import radius_filter

    end, tolerance = map(_rational, (end, tolerance))
    if tolerance <= 0 or end < 0 or max_cells <= 0 or max_depth <= 0:
        raise ValueError("Bad accuracy, horizon or budget")
    steps = tuple(steps)
    if end and (
        not steps
        or any(cell.width <= 0 for cell in steps)
        or not steps[0].clock(0).contains(0)
    ):
        raise ValueError("Need a forward chain from zero")
    m = RadiusModel.build(data)
    endpoint = gt.at_time(steps, end, rounds=data.bits // 2) if end else data.state
    positions = data.positions(endpoint)
    centered = tuple(
        gf.multiply(
            I.point(mi, data.bits).sqrt(),
            gf.diff(q, gf.vector_sum((data.center, gf.multiply(end, data.drift)))),
        )
        for mi, q in zip(data.masses, positions)
    )
    size = max(1, m.radius(endpoint).upper)
    goal = tolerance / (2 * size)
    samples = [m.radius(data.state), m.radius(endpoint)]
    for cell in steps:
        if cell.clock(1).upper <= end:
            samples.append(m.radius(cell.endpoint()))
    upper = min(r.upper for r in samples)
    lower = min(r.lower for r in samples)
    cells = 0

    def visit(step, filter_box, a, b, depth):
        nonlocal cells, lower, upper
        if step.clock(a).lower > end:
            return
        cells += 1
        if cells > max_cells:
            raise UnverifiedStep("Record cell budget exhausted")
        # Endpoints are already included. Any other minimum has D=0,
        # including a minimum occurring at a binary.
        radius = filter_box(a, b)
        if radius is None:
            return
        if step.clock(b).upper <= end:
            upper = min(upper, radius.upper)
        if radius.lower >= upper - goal:
            lower = min(lower, radius.lower)
            return
        if depth >= max_depth:
            raise UnverifiedStep("Record depth budget exhausted")
        mid = (a + b) / 2
        if step.clock(mid).upper <= end:
            upper = min(upper, m.radius(step.box(mid, mid)).upper)
        visit(step, filter_box, a, mid, depth + 1)
        visit(step, filter_box, mid, b, depth + 1)

    if end:
        for cell in steps:
            if cell.clock(0).lower > end:
                break
            visit(cell, radius_filter(m, cell), F(0), F(1), 0)
    if lower > upper:
        # A trial upper bound can be attained at a newly tested point.
        # All true extrema are covered by the two ends and D=0 pieces.
        raise ArithmeticError("Inconsistent record bounds")
    minimum = I.bounds(lower, upper, data.bits)
    weighted = tuple(gf.multiply(minimum, row) for row in centered)
    if (
        minimum.width > tolerance
        or max(x.width for x in gf.flatten(weighted)) > tolerance
    ):
        raise UnverifiedStep("Record or endpoint error too wide")
    return Record(end, minimum, weighted, positions, steps, cells)


def record(
    positions,
    velocities,
    end,
    *,
    masses=(1, 1, 1),
    gravity=1,
    tolerance=F(1, 1 << 24),
    initial=None,
    schedule=None,
    rounds=5,
    **options,
):
    """Return (running minimum, weighted state), with zero padding at a triple.

    No energy or spin promise. On a tail, positions=None and the returned
    box includes all admissible continuations. An inconclusive finite resource
    budget raises UnverifiedStep.
    """
    from .orbit import _refine, _segments

    end = _rational(end)
    if end < 0:
        raise ValueError("Use nonnegative horizons")

    def run(data, plan, tol):
        m = RadiusModel.build(data)
        checked = 0
        for tr in _segments(data, plan, 1):
            if tr.clock.lower >= end:
                return on_prefix(data, tr.steps, end, tolerance=tol, **options)
            if not tr.steps:
                result = _small_tail(m, end, data.state, (), tol)
                if result:
                    return result
            for j in range(checked, len(tr.steps)):
                result = _small_tail(
                    m, end, tr.steps[j].endpoint(), tr.steps[: j + 1], tol
                )
                if result:
                    return result
            checked = len(tr.steps)
        raise UnverifiedStep(
            "Neither endpoint nor a sufficiently small record was reached"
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

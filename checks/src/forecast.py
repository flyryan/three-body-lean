"""Certified Cartesian positions and closed-window extrema for three masses.

Use predict(q, v, times, windows=..., ...) or run python3 -m src.predict.
Coordinates, masses, times and G are integers or fractions.Fraction.
Windows use zero-based body indices or 'I' for centered mass inertia.

The native planner has a finite budget. Add series_rounds=None to allow
unbounded Python fallback on the domain promised in research/prediction.md.
No result is inferred from failure to meet a finite budget.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import islice
from math import isqrt

from . import global_flow as gf
from . import orbit, series_cells, stable_events
from .closed_window import Extrema, Window, extrema
from .validated_three_body import PAIRS, UnverifiedStep, _rational
from .validated_three_body import Interval as I


@dataclass(frozen=True)
class Search:
    """Optional search for strict pair minima in (0, through) below cutoff."""

    through: F
    cutoff: F
    required: bool = False

    def __post_init__(self):
        object.__setattr__(self, "through", _number(self.through))
        object.__setattr__(self, "cutoff", _number(self.cutoff))
        if type(self.required) is not bool:
            raise TypeError("required must be Boolean")
        if min(self.through, self.cutoff) <= 0:
            raise ValueError("Specify a positive horizon and cutoff")


@dataclass(frozen=True)
class SeriesPlan:
    bits: int
    degree: int


@dataclass(frozen=True)
class Prediction:
    method: str
    bits: int
    times: tuple
    positions: tuple
    velocity_times: tuple
    velocities: tuple
    extrema: tuple
    traces: tuple
    terminal: F | None
    search: Search | None
    events: tuple | None
    unresolved: str | None

    @property
    def max_width(self):
        """Maximum width over requested coordinates and extreme values."""
        return max(
            [
                x.width
                for rows in self.positions + self.velocities
                for x in gf.flatten(rows)
            ]
            + [z.width for w in self.extrema for z in (w.minimum, w.maximum)]
            + [F(0)]
        )


def _number(x):
    if isinstance(x, bool):
        raise TypeError("Booleans are not coordinates")
    return _rational(x)


def _rows(q):
    if q is None or len(q) != 3 or any(len(r) != 3 for r in q):
        raise ValueError("Use three rows of three coordinates each")
    return tuple(tuple(map(_number, row)) for row in q)


def _vectors(rows, m):
    center = tuple(sum(u * w for u, w in zip(col, m)) / sum(m) for col in zip(*rows))
    return center, tuple(gf.diff(r, center) for r in rows)


def _parabolic(q, v, m, G):
    """Exact sufficient test. Derive velocity ratio and test all 9 forces."""
    c, x = _vectors(q, m)
    d, w = _vectors(v, m)
    rate = next(s / z for s, z in zip(gf.flatten(w), gf.flatten(x)) if z)
    if not rate or any(gf.multiply(rate, u) != y for u, y in zip(x, w)):
        return None
    gaps = {}
    for i, j in PAIRS:
        r2 = sum(z * z for z in gf.diff(q[i], q[j]))
        r = F(isqrt(r2.numerator), isqrt(r2.denominator))
        if r * r != r2:
            return None
        gaps[i, j] = gaps[j, i] = r
    for i in range(3):
        acc = gf.vector_sum(
            gf.multiply(G * m[j] / gaps[i, j] ** 3, gf.diff(x[j], x[i]))
            for j in range(3)
            if j != i
        )
        if acc != gf.multiply(-rate * rate / 2, x[i]):
            return None
    inertia = sum(m[i] * m[j] * gaps[i, j] ** 2 for i, j in PAIRS) / sum(m)
    return -2 / (3 * rate), c, d, x, gaps, inertia


def _scale(t, T, bits):
    """(1 - t/T)^(2/3) before or at the derived terminal time."""
    z = 1 - t / T
    if z < 0:
        raise ValueError("Requested time extends past a proved total collision")
    target = z * z * (1 << (3 * bits))
    n = target.__floor__()
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return I(lo, lo if lo**3 == target else hi, bits)


def _homothety(params, times, vt, windows, search, tol):
    T, c, d, x, gaps, inertia = params
    if T in vt:
        raise ValueError("Velocity is singular at a total collision")
    if search and 0 < T < search.through:
        raise ValueError("Search extends past a proved total collision")
    bits = 64
    while True:

        def point(t, bits=bits):
            a = _scale(t, T, bits)
            center = gf.vector_sum((c, gf.multiply(t, d)))
            return tuple(gf.vector_sum((center, gf.multiply(a, row))) for row in x)

        def velocity(t, bits=bits):
            da = _scale(t, T, bits) * (-2 / (3 * (T - t)))
            return tuple(gf.vector_sum((d, gf.multiply(da, row))) for row in x)

        def endpoint(w, t, bits=bits):
            a = _scale(t, T, bits)
            return a.square() * inertia if w.key == "I" else a * gaps[w.key]

        def measure(w):
            a, b = sorted((w.start, w.stop), reverse=T > 0)
            return Extrema(w, endpoint(w, a), endpoint(w, b))

        result = Prediction(
            "parabolic",
            bits,
            times,
            tuple(map(point, times)),
            vt,
            tuple(map(velocity, vt)),
            tuple(map(measure, windows)),
            (),
            T,
            search,
            () if search else None,
            None,
        )
        if result.max_width <= tol:
            return result
        bits *= 2


def _plans(tol, native_rounds, series_rounds):
    if native_rounds and tol >= F(1, 1 << 1024):
        yield from islice(orbit.plans(tol), native_rounds)
    count = 0
    degree = max(48, tol.denominator.bit_length() - tol.numerator.bit_length() + 22)
    while series_rounds is None or count < series_rounds:
        yield SeriesPlan(128 + 3 * degree, degree)
        degree *= 2
        count += 1


def _trace(data, sign, target, plan):
    if isinstance(plan, SeriesPlan):
        cells = series_cells.chain(data, sign, target, plan.degree, 4 * plan.degree)
        return orbit.Trace(data, cells, plan)
    for tr in orbit._segments(data, plan, sign):
        if not target or (tr.clock * sign).lower > target:
            return tr
    raise UnverifiedStep("Regularized time budget exhausted")


def _read(data, plan, times, vt, windows, search, tol):
    points = times + vt + tuple(t for w in windows for t in (w.start, w.stop))
    if search:
        points += (search.through,)
    traces = {}
    if min(points) < 0:
        traces[-1] = _trace(data, -1, -min(points), plan)
    if max(points) >= 0:
        traces[1] = _trace(data, 1, max(points), plan)

    def measure(w):
        if w.start < 0 < w.stop:
            a = extrema(traces[-1], Window(w.key, w.start, 0), tol)
            b = extrema(traces[1], Window(w.key, 0, w.stop), tol)
            x, y = a.minimum, b.minimum
            u, v = a.maximum, b.maximum
            return Extrema(
                w,
                I(min(x.lo, y.lo), min(x.hi, y.hi), plan.bits),
                I(max(u.lo, v.lo), max(u.hi, v.hi), plan.bits),
                a.subdivisions + b.subdivisions,
            )
        return extrema(traces[-1 if w.start < 0 else 1], w, tol)

    rows = tuple(traces[-1 if t < 0 else 1].positions(t) for t in times)
    if any(x.width > tol for q in rows for x in gf.flatten(q)):
        raise UnverifiedStep("Position enclosure too wide")
    try:
        rates = tuple(traces[-1 if t < 0 else 1].velocities(t) for t in vt)
    except (ValueError, ZeroDivisionError) as exc:
        raise UnverifiedStep("Velocity requires an ordinary query point") from exc
    if any(x.width > tol for v in rates for x in gf.flatten(v)):
        raise UnverifiedStep("Velocity enclosure too wide")
    values = tuple(map(measure, windows))
    events = unresolved = None
    if search:
        try:
            events, _ = stable_events.minima(
                data, traces[1].steps, search.through, search.cutoff
            )
            if any(max(e.time.width, e.distance.width) > tol for e in events):
                raise UnverifiedStep("Certified count with insufficient event accuracy")
        except UnverifiedStep as exc:
            if search.required:
                raise
            events = None
            unresolved = str(exc)
    name = "series" if isinstance(plan, SeriesPlan) else "native"
    return Prediction(
        name,
        plan.bits,
        times,
        rows,
        vt,
        rates,
        values,
        tuple(traces.values()),
        None,
        search,
        events,
        unresolved,
    )


def predict(
    positions,
    velocities,
    times=(),
    *,
    velocity_times=(),
    windows=(),
    search=None,
    masses=(1, 1, 1),
    gravity=1,
    initial=None,
    tolerance=F(1, 10**10),
    native_rounds=4,
    series_rounds=0,
):
    """Return dyadic enclosures of width <= tolerance.

    Request velocities only at ordinary points via velocity_times.
    With explicit q,v, a force identity also handles exact parabolic
    homotheties through their triple endpoint. A refining initial(bits)
    callback in place of q,v supplies certified Cartesian interval rows.
    A failed optional Search leaves events=None with a diagnostic. An empty
    tuple of events means a proved count of zero. A required search needs
    the margin of encounter_count.md for guaranteed termination.
    """
    for count in [native_rounds, *([] if series_rounds is None else [series_rounds])]:
        if type(count) is not int or count < 0:
            raise ValueError("Round limits must be nonnegative integers")
    times = tuple(map(_number, times))
    vt = tuple(map(_number, velocity_times))
    windows = tuple(windows)
    if not all(isinstance(w, Window) for w in windows):
        raise TypeError("Expected Window objects")
    if search is not None and not isinstance(search, Search):
        raise TypeError("Expected a Search object")
    if not times and not vt and not windows and not search:
        raise ValueError("Specify at least one position, velocity, window or search")
    m = tuple(map(_number, masses))
    G, tol = map(_number, (gravity, tolerance))
    if len(m) != 3 or min(*m, G, tol) <= 0:
        raise ValueError("Three positive masses, positive G and tolerance required")
    if initial is None:
        q, v = _rows(positions), _rows(velocities)
        if len(set(q)) != 3:
            raise ValueError("Use an ordinary start with three distinct positions")
        params = _parabolic(q, v, m, G)
        if params:
            return _homothety(params, times, vt, windows, search, tol)
    elif positions is not None or velocities is not None or not callable(initial):
        raise ValueError("Use explicit data or an initial(bits) callback")

    last = "no available plan"
    native_error = None
    for plan in _plans(tol, native_rounds, series_rounds):
        if native_error is not None and isinstance(plan, orbit.Plan):
            continue
        try:
            if initial is not None:
                q, v = initial(plan.bits)
            data = gf.prepare(q, v, m, G, plan.bits)
        except (ValueError, UnverifiedStep, ZeroDivisionError) as exc:
            last = str(exc)
            continue
        try:
            return _read(data, plan, times, vt, windows, search, tol)
        except (UnverifiedStep, ZeroDivisionError) as exc:
            last = str(exc)
        except (OSError, RuntimeError, ValueError) as exc:
            if isinstance(plan, SeriesPlan):
                raise
            native_error = str(exc)
            last = "Native path unavailable. " + native_error.splitlines()[0]
    raise UnverifiedStep(f"Finite budget exhausted. {last}")

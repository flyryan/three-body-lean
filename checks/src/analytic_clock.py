"""Validated quadrature and inversion of the global analytic clock (AE2).

Build from a consecutive, certified global_taylor chain from the same Data
and origin.  This implementation reads every cell. It verifies the analytic
time change independently of the separate multirevolution algorithm.
"""

from __future__ import annotations

from bisect import bisect_left
from dataclasses import dataclass
from fractions import Fraction as F

from flint import arb, arb_poly, arb_series, ctx, fmpq

from . import global_flow as gf
from .closest_triple import RadiusModel
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


def _dyadic(a):
    m, s = a.man_exp()
    return F(int(m)) * F(2) ** int(s)


def _interval(a, bits):
    if not a.is_finite():
        raise UnverifiedStep("Nonfinite clock enclosure")
    return I.bounds(_dyadic(a.lower()), _dyadic(a.upper()), bits)


def _ball(x):
    if isinstance(x, I):
        return arb((x.lo + x.hi, -x.bits - 1), (x.hi - x.lo, -x.bits - 1))
    return arb(fmpq(x.numerator, x.denominator))


def _xi(e, s):
    if max(abs(s.lower), abs(s.upper)) > 100000:
        raise UnverifiedStep("Clock magnitude exceeds expanded-output budget")
    with ctx.workprec(s.bits + 32):
        return _interval(_ball(e) + _ball(s).sinh(), s.bits)


def _positive(x):
    if not x[0] > 0:
        raise UnverifiedStep("Unresolved root or inverse on clock panel")
    return x


def _norm2(x):
    return sum(t * t for t in x)


def _tubes(step):
    """Arb polynomials with the uniform error in the constant coefficient."""
    return tuple(
        arb_poly(
            [
                arb((row[0], -step.bits), (radius, -step.bits)),
                *(arb((x, -step.bits)) for x in row[1:]),
            ]
        )
        for row, radius in zip(step.coefficients, step.radii, strict=True)
    )


def radius_filter(model, step):
    """Retain cancellation in I and D before ranging over cell subintervals."""
    with ctx.workprec(step.bits + 32):
        u, v, _, _, _, a, _ = gf.blocks(_tubes(step))
        rho = tuple(_norm2(row) for row in u)
        squared = (
            a * a * a * a * sum(_ball(w) * r * r for w, r in zip(model.weights, rho))
        )
        d = sum(_ball(c) * gf.dot(s, b) for c, s, b in zip(model.factors, u, v))

    def bound(lo, hi):
        with ctx.workprec(step.bits + 32):
            x = _ball((lo + hi) / 2) + arb(0, _ball((hi - lo) / 2))
            if not d(x).contains(0):
                return None
            z = _interval(squared(x), step.bits)
            return I(max(0, z.lo), z.hi, z.bits).sqrt()

    return bound


def _field(rows, coeffs):
    """Evaluate the two rates without dividing by any individual gap."""
    w, factors, G, c, J2, E, unit2, turn, intrinsic = coeffs
    U, V, h, _, _, a, _ = gf.blocks(rows)
    rho = tuple(map(_norm2, U))
    r2 = _positive(sum(b * r * r for b, r in zip(w, rho)))
    r = r2.sqrt()
    D = sum(b * gf.dot(u, v) for b, u, v in zip(factors, U, V)) / _positive(h)
    A = _positive(a) * a
    B = E * A
    P = _positive(B * B + unit2 * unit2 / r2).sqrt()
    motion = (D * D + J2 / _positive(A)) / r2
    K = _positive(P + motion)
    diff = unit2 * unit2 / (_positive(P + B) * r2) if B[0] > 0 else _positive(P - B)
    y = _positive(diff / K)
    k = K.sqrt()
    eta = (
        (G / (unit2 * turn))
        * h
        * k
        * (
            K * rho[0] * rho[1] * rho[2]
            + sum(d * rho[j] * rho[l] for d, (j, l) in zip(c, gf.OTHERS))
        )
    )
    if intrinsic:
        plus = unit2 * unit2 / (diff * r2) if B[0] < 0 else _positive(P + B)
        L = _positive(unit2 / r + plus / 2 + motion)
        sigma = eta * unit2 / (r * K) * _positive(L / K).sqrt()
    else:
        sigma = eta * (unit2 / (r * K) + y * y.sqrt())
    return eta, sigma


def _panel(step, polys, coeffs, x0, x1, n):
    width = _ball(x1 - x0)

    def sample(offset):
        line = arb_poly([offset, width])
        # This is a polynomial translation *before* truncation. In the
        # remainder test the constant term is the whole real interval.
        rows = tuple(arb_series(p(line), n + 1) for p in polys)
        return _field(rows, coeffs)

    left = sample(_ball(x0))
    ranges = sample(_ball((x0 + x1) / 2) + arb(0, width / 2))
    scale = width * _ball(step.width)

    def integrate(f, g):
        if min(f.prec, g.prec) <= n:
            raise ArithmeticError("Lost series terms")
        # For 0<=u<=1 the integration weights have fixed sign. At each
        # evaluation the unknown state residual may take a different value.
        p = tuple(
            _interval((f[j] if j < n else g[j]) * scale / (j + 1), step.bits)
            for j in range(n + 1)
        )
        return p

    return tuple(integrate(f, g) for f, g in zip(left, ranges))


def _increment(p, x):
    total = p[-1]
    for coef in reversed(p[:-1]):
        total = coef + total * x
    return x * total


@dataclass(frozen=True)
class Panel:
    lo: F
    hi: F
    eta: I
    sigma: I
    eta_increment: tuple
    sigma_increment: tuple

    def evaluate(self, index):
        if not self.lo <= index <= self.hi:
            raise ValueError("Outside panel")
        u = (index - self.lo) / (self.hi - self.lo)
        eta = self.eta + _increment(self.eta_increment, u)
        sigma = self.sigma + _increment(self.sigma_increment, u)
        return eta, sigma, _xi(eta, sigma)


@dataclass(frozen=True)
class Reading:
    time: I
    eta: I
    sigma: I
    xi: I
    state: tuple
    positions: tuple
    left: F
    right: F


def _hull(items):
    a, *others = items
    return I(min(x.lo for x in (a, *others)), max(x.hi for x in (a, *others)), a.bits)


@dataclass(frozen=True)
class Trace:
    data: gf.Data
    steps: tuple
    normalized: bool
    intrinsic: bool
    panels: tuple
    ends: tuple

    def _rates(self, index):
        if not 0 <= index <= len(self.steps):
            raise ValueError("Outside trace")
        j = bisect_left(self.ends, index)
        return self.panels[j].evaluate(index)

    def _clock(self, index):
        j = min(int(index), len(self.steps) - 1)
        return self.steps[j].clock(index - j)

    def window(self, left, right):
        """Indices in cells, including fractional progress inside each cell."""
        left, right = map(_rational, (left, right))
        if not 0 <= left <= right <= len(self.steps):
            raise ValueError("Outside trace")
        groups = []
        for j in range(
            min(int(left), len(self.steps) - 1), min(int(right) + 1, len(self.steps))
        ):
            groups.append(self.steps[j].box(max(0, left - j), min(1, right - j)))
        state = tuple(_hull(col) for col in zip(*groups))
        # The four clocks are monotone, even through a binary.
        time = _hull((self._clock(left), self._clock(right)))
        eta, sigma, xi = (
            _hull(pair) for pair in zip(self._rates(left), self._rates(right))
        )
        state = (*state[:-1], time)
        return Reading(
            time, eta, sigma, xi, state, self.data.positions(state), left, right
        )

    def at_index(self, index):
        return self.window(index, index)

    def _inverse(self, lower, upper, method, rounds):
        lower, upper = map(_rational, (lower, upper))
        if lower > upper or type(rounds) is not int or rounds < 0:
            raise ValueError("Invalid window or depth")
        sign = 1 if self.steps[0].width > 0 else -1
        end = F(len(self.steps))
        lo, hi = (lower, upper) if sign > 0 else (-upper, -lower)
        if (sign * method(F(0))).upper > lo or (sign * method(end)).lower < hi:
            raise UnverifiedStep("Trace does not bracket this observation")
        left, b = F(0), end
        for _ in range(rounds):
            m = (left + b) / 2
            if (sign * method(m)).upper < lo:
                left = m
            else:
                b = m
        a, right = F(0), end
        for _ in range(rounds):
            m = (a + right) / 2
            if (sign * method(m)).lower > hi:
                right = m
            else:
                a = m
        return self.window(left, right)

    def physical(self, time, upper=None, *, rounds=88):
        return self._inverse(
            time, time if upper is None else upper, self._clock, rounds
        )

    def parameter(self, xi, upper=None, *, rounds=88):
        return self._inverse(
            xi, xi if upper is None else upper, lambda x: self._rates(x)[-1], rounds
        )


def trace(
    data,
    steps,
    *,
    order=20,
    accuracy=42,
    max_depth=10,
    max_panels=100000,
    normalized=True,
    intrinsic=False,
):
    """Integrate (AE2) on a certified consecutive chain from the initial state.

    accuracy specifies an absolute goal for each panel increment before
    applying sinh. Readings themselves carry the accumulated error bounds.
    The default uses the mass normalization and turn unit (AE10). Set
    normalized=False for (AE2), or intrinsic=True for the slow rate (AL1).
    """
    steps = tuple(steps)
    if not steps or min(order, accuracy, max_panels) <= 0 or max_depth < 0:
        raise ValueError("Bad integration budget")
    if any(s.width * steps[0].width <= 0 or s.bits != data.bits for s in steps):
        raise ValueError("Incompatible cells")
    if not steps[0].clock(0).contains(0):
        raise ValueError("Chain must start at the origin")
    if intrinsic and not normalized:
        raise ValueError("The intrinsic clock uses normalized units")
    model = RadiusModel.build(data)
    panels = []
    eta = sigma = I.point(0, data.bits)
    tol = F(1, 1 << accuracy)

    def visit(j, x0, x1, depth):
        nonlocal eta, sigma
        if len(panels) >= max_panels:
            raise UnverifiedStep("Clock panel cap reached")
        try:
            p, q = _panel(steps[j], polys, coeffs, x0, x1, order)
            e, s = _increment(p, 1), _increment(q, 1)
            if max(e.width, s.width) > tol:
                raise UnverifiedStep("Clock panel uncertainty exceeds tolerance")
        except (UnverifiedStep, ZeroDivisionError) as why:
            if depth >= max_depth:
                raise UnverifiedStep(f"Clock cell {j} at depth {depth}: {why}") from why
            mid = (x0 + x1) / 2
            visit(j, x0, mid, depth + 1)
            visit(j, mid, x1, depth + 1)
            return
        panels.append(Panel(j + x0, j + x1, eta, sigma, p, q))
        eta += e
        sigma += s

    with ctx.workprec(data.bits + 32):
        cap = ctx.cap
        try:
            ctx.cap = order + 1
            J2 = sum(x.square() for x in data.angular_momentum())
            coeffs = (
                tuple(map(_ball, model.weights)),
                tuple(map(_ball, model.factors)),
                _ball(data.C),
                tuple(
                    _ball(data.gravity * data.masses[i] * data.masses[k])
                    for i, k in gf.EDGES
                ),
                _ball(J2),
                _ball(data.energy),
                _ball(model.kappa) if normalized else arb(1),
                2 * arb.pi() if normalized else arb(1),
                intrinsic,
            )
            for j, step in enumerate(steps):
                polys = _tubes(step)
                visit(j, F(0), F(1), 0)
        finally:
            ctx.cap = cap
    return Trace(
        data, steps, normalized, intrinsic, tuple(panels), tuple(p.hi for p in panels)
    )


def physical_clock_step(data, step, elapsed):
    """Tighten physical times by integrating the positive rate separately.

    The input elapsed interval must cover the true time at this cell's start.
    For a fixed x, evaluate C a^3 h rho_1 rho_2 rho_3 on each polynomial
    plus its error. Integration of coefficient balls gives a pointwise
    integral bound because every monomial is nonnegative on [0,1]. No
    assumption is made about derivatives or correlations of the errors.
    """
    if data.bits != step.bits or elapsed.bits != data.bits:
        raise ValueError("Inconsistent clock precision")
    with ctx.workprec(data.bits + 32):
        U, _, h, _, _, a, _ = gf.blocks(_tubes(step))
        p = a * a * a * h
        for row in U:
            p *= _norm2(row)
        inc = p.integral() * _ball(data.C) * _ball(step.width)

    def sample(x):
        x = _rational(x)
        if not 0 <= x <= 1:
            raise ValueError("Outside step")
        with ctx.workprec(data.bits + 32):
            new = elapsed + _interval(inc(_ball(x)), data.bits)
        old = step.clock(x)
        return I(max(old.lo, new.lo), min(old.hi, new.hi), data.bits)

    return sample

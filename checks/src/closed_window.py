"""Certified extrema of all-pair distance or inertia on a closed window.

No event simplicity or isolated extremizer is required. Exact integer
Bernstein subdivisions are performed on one scalar polynomial at a time.
See research/prediction.md for the error propagation and termination.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import comb, factorial, lcm

from . import global_events as ge
from . import global_flow as gf
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


@dataclass(frozen=True)
class Window:
    """Keys are zero-based body pairs, or 'I' for centered mass inertia."""

    key: tuple[int, int] | str
    start: F
    stop: F

    def __post_init__(self):
        key = self.key
        if key != "I":
            if (
                not isinstance(key, (list, tuple))
                or len(key) != 2
                or any(type(i) is not int or i not in (0, 1, 2) for i in key)
                or key[0] == key[1]
            ):
                raise ValueError("Use distinct zero-based body indices or 'I'")
            object.__setattr__(self, "key", tuple(sorted(key)))
        object.__setattr__(self, "start", _rational(self.start))
        object.__setattr__(self, "stop", _rational(self.stop))
        if self.stop < self.start:
            raise ValueError("Reversed window")

    @property
    def index(self):
        if self.key == "I":
            return None
        return ((0, 1), (1, 2), (0, 2)).index(self.key)


@dataclass(frozen=True)
class Extrema:
    window: Window
    minimum: I
    maximum: I
    subdivisions: int = 0


def _product(a, b):
    """Exact signed Kronecker convolution, including zero and negative entries."""
    shift = (
        max(abs(v).bit_length() for v in a)
        + max(abs(v).bit_length() for v in b)
        + min(len(a), len(b)).bit_length()
        + 1
    )

    def pack(row):
        z = 0
        for x in reversed(row):
            z = (z << shift) + x
        return z

    u = pack(a) * pack(b)
    unit = 1 << shift
    mask = unit - 1
    values = []
    for _ in range(len(a) + len(b) - 1):
        v = u & mask
        if v >= unit // 2:
            v -= unit
        values.append(v)
        u = (u - v) >> shift
    if u:
        raise ArithmeticError("Convolution did not fit")
    return values


def _square(p):
    return _product(p, p)


def _trim(row, limit):
    """Drop only a terminal segment within the indicated coefficient budget."""
    amount = 0
    while len(row) > 1 and amount + abs(row[-1]) <= limit:
        amount += abs(row.pop())
    return amount


def _gap(cell, index):
    p, r = cell.coefficients, cell.radii
    a = sum(map(abs, p[-2]))
    i = 4 * index
    norms = tuple(sum(map(abs, v)) for v in p[i : i + 4])
    un = sum(x * x for x in norms)
    total = sum((x + y) ** 2 for x, y in zip(norms, r[i : i + 4], strict=True))
    error = (a + r[-2]) ** 2 * total - a * a * un
    rho = list(map(sum, zip(*(_square(v) for v in p[i : i + 4]), strict=True)))
    return _product(_square(p[-2]), rho), error


def _observable(data, cell, index, tol):
    """Return integer power coefficients, uniform error and denominator."""
    scale = 1 << (4 * cell.bits)
    if index is not None:
        row, err = _gap(cell, index)
    else:
        w = tuple(
            data.masses[i] * data.masses[j] / sum(data.masses) for i, j in gf.EDGES
        )
        denom = lcm(*(x.denominator for x in w))
        size = scale * scale * denom
        row = []
        err = 0
        for j, weight in enumerate(w):
            p, e = _gap(cell, j)
            norm = sum(map(abs, p))
            k = int(weight * denom)
            e += _trim(
                p, min(scale, (tol * size / (256 * k * (scale + e + norm))).__floor__())
            )
            err += k * e * (2 * norm + e)
            square = _square(p)
            row.extend([0] * max(0, len(square) - len(row)))
            for i, v in enumerate(square):
                row[i] += k * v
        scale = size
    err += _trim(row, (tol * scale / 64).__floor__())
    return row, err, scale


def _bernstein(row, left, right):
    """Map p to [left,right]. Encode coefficients with one denominator."""
    n = len(row) - 1
    denom = 1
    if left or right != 1:
        q = lcm(left.denominator, right.denominator)
        l = int(q * left)
        h = int(q * (right - left))
        power = [row[-1]]
        for y in reversed(row[:-1]):
            denom *= q
            nxt = [power[0] * l + y * denom]
            nxt.extend(power[i] * l + power[i - 1] * h for i in range(1, len(power)))
            nxt.append(power[-1] * h)
            power = nxt
        row = power
    factor = factorial(n)
    base = [a * (factor // comb(n, k)) for k, a in enumerate(row)]
    # Pascal transform; b_i=sum_{k<=i} C(i,k) base_k.
    values = [base[0]]
    for _ in range(n):
        base = [a + b for a, b in zip(base, base[1:])]
        values.append(base[0])
    return values, denom * factor


def _split(b):
    """Exact de Casteljau at 1/2. Multiply denominator by 2^degree."""
    n = len(b) - 1
    left = [b[0] << n]
    right = [b[-1] << n]
    for k in range(n - 1, -1, -1):
        b = [v + w for v, w in zip(b, b[1:])]
        left.append(b[0] << k)
        right.append(b[-1] << k)
    return left, right[::-1]


def polynomial_extrema(row, left, right, scale, tolerance, bits):
    """Ranges of the two extreme values of a scalar integer polynomial / scale."""
    if not row or not 0 <= left <= right <= 1 or scale <= 0 or tolerance <= 0:
        raise ValueError("Invalid polynomial or range")
    b, denom = _bernstein(row, _rational(left), _rational(right))
    total = 0
    stack = [(b, denom * scale)]
    minlo = minhi = maxlo = maxhi = None
    while stack:
        z, d = stack.pop()
        low = min(z)
        high = max(z)
        lo, hi = sorted((z[0], z[-1]))
        if high - low > tolerance * d:
            if lo == low and hi == high:
                # The two attained endpoints realize the convex-hull bounds.
                pass
            elif all(a <= b for a, b in zip(z, z[1:])) or all(
                a >= b for a, b in zip(z, z[1:])
            ):
                low, high = lo, hi
            else:
                left_half, right_half = _split(z)
                total += 1
                d <<= len(row) - 1
                stack.extend([(left_half, d), (right_half, d)])
                continue
        x = I.bounds(F(low, d), F(lo, d), bits)
        y = I.bounds(F(hi, d), F(high, d), bits)
        minlo = x.lo if minlo is None else min(minlo, x.lo)
        minhi = x.hi if minhi is None else min(minhi, x.hi)
        maxlo = y.lo if maxlo is None else max(maxlo, y.lo)
        maxhi = y.hi if maxhi is None else max(maxhi, y.hi)
    return I(minlo, minhi, bits), I(maxlo, maxhi, bits), total


def sample(data, y, index):
    if index is not None:
        return ge.distance(y, index)
    m = data.masses
    return sum(
        ge.distance(y, k).square() * (m[i] * m[j] / sum(m))
        for k, (i, j) in enumerate(gf.EDGES)
    )


def _portions(step, A, B, sign, rounds):
    """Yield (left,right,certain). All uncertain parts touch a possible cut."""

    def clock(x):
        return step.clock(x) * sign

    first, last = clock(0), clock(1)
    if first.lower > B or last.upper < A:
        return
    if first.lower >= A and last.upper <= B:
        yield F(0), F(1), True
        return

    def search(test, upper):
        lo, hi = F(0), F(1)
        for _ in range(rounds):
            mid = (lo + hi) / 2
            if test(clock(mid)):
                lo = mid
            else:
                hi = mid
        return hi if upper else lo

    # Endpoint scores need not be monotone interval bounds. Each accepted
    # inequality applies to the true, monotone clock itself.
    left = F(0) if first.upper >= A else search(lambda c: c.upper < A, False)
    right = F(1) if last.lower <= B else search(lambda c: c.lower <= B, True)
    lo = (
        F(0)
        if first.lower >= A
        else None
        if last.lower < A
        else search(lambda c: c.lower < A, True)
    )
    hi = (
        F(1)
        if last.upper <= B
        else None
        if first.upper > B
        else search(lambda c: c.upper <= B, False)
    )
    if lo is None or hi is None or hi < lo:
        yield left, right, False
        return
    if left < lo:
        yield left, lo, False
    yield lo, hi, True
    if hi < right:
        yield hi, right, False


def extrema(trace, window, tolerance, *, rounds=None):
    """Evaluate one window in a single forward or backward trace from zero."""
    tol = _rational(tolerance)
    bits = trace.data.bits
    if rounds is None:
        rounds = bits // 2
    if tol <= 0 or type(rounds) is not int or rounds < 0:
        raise ValueError("Invalid tolerances")
    d = trace.data
    index = window.index
    sign = -1 if window.start < 0 else 1
    A, B = sorted((window.start * sign, window.stop * sign))
    if A < 0:
        raise ValueError("Split windows at zero")
    ends = [sample(d, trace.state(t * sign), index) for t in (A, B)]
    minlo = min(z.lo for z in ends)
    minhi = min(z.hi for z in ends)
    maxlo = max(z.lo for z in ends)
    maxhi = max(z.hi for z in ends)
    subdivisions = 0
    for step in trace.steps if A < B else ():
        if step.width * sign <= 0:
            raise ValueError("Incorrect time direction")
        for left, right, certain in _portions(step, A, B, sign, rounds):
            if not certain:
                z = sample(d, step.box(left, right), index)
                minlo = min(minlo, z.lo)
                maxhi = max(maxhi, z.hi)
                continue
            z = None
            if index is not None:
                rate = ge.radial(d, step.box(left, right), index)
                if rate.lo > 0 or rate.hi < 0:
                    z = [sample(d, step.box(t, t), index) for t in (left, right)]
            if z is not None:
                small = I(min(v.lo for v in z), min(v.hi for v in z), bits)
                large = I(max(v.lo for v in z), max(v.hi for v in z), bits)
            else:
                row, err, scale = _observable(d, step, index, tol)
                small, large, count = polynomial_extrema(
                    row, left, right, scale, tol / 4, bits
                )
                subdivisions += count
                error = -(((-err) << bits) // scale)
                small = I(small.lo - error, small.hi + error, bits)
                large = I(large.lo - error, large.hi + error, bits)
            minlo = min(minlo, small.lo)
            minhi = min(minhi, small.hi)
            maxlo = max(maxlo, large.lo)
            maxhi = max(maxhi, large.hi)
    small = I(max(minlo, 0), minhi, bits)
    large = I(max(maxlo, 0), maxhi, bits)
    if max(small.width, large.width) > tol:
        raise UnverifiedStep("Window precision not attained")
    return Extrema(window, small, large, subdivisions)

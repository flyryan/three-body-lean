"""Uncapped, certified Taylor cells with no native extension.

The local scale and clock are reset to 1 and 0 on every cell. Work with
the first 27 coordinates of global_flow, relative sqrt(perimeter), and
(t-t_start)/(C a_start**3). The coefficient test in prediction.md works
also with the signed step reversed. All rounding is outwards.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F

from . import global_flow as gf
from .global_taylor import _horner
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep


def _mul(x, y, bits):
    a, b = x
    c, d = y
    products = a * c, a * d, b * c, b * d
    return min(products) >> bits, -((-max(products)) >> bits)


def _convolve(x, y, k, bits):
    lo = hi = 0
    for j in range(k + 1):
        a, b = x[j]
        c, d = y[k - j]
        if a >= 0:
            if c >= 0:
                lo += a * c
                hi += b * d
            elif d <= 0:
                lo += b * c
                hi += a * d
            else:
                lo += b * c
                hi += b * d
        elif b <= 0:
            if c >= 0:
                lo += a * d
                hi += b * c
            elif d <= 0:
                lo += b * d
                hi += a * c
            else:
                lo += a * d
                hi += a * c
        elif c >= 0:
            lo += a * d
            hi += b * d
        elif d <= 0:
            lo += b * c
            hi += a * c
        else:
            lo += min(a * d, b * c)
            hi += max(a * c, b * d)
    return lo >> bits, -((-hi) >> bits)


def _coefficients(data, state, degree):
    """True Taylor coefficients in s, with interval input and rounding."""
    nodes, out = gf.graph(data.coeff)
    bits = data.bits
    one = 1 << bits
    polynomials = [[] for _ in nodes]
    for row, x in zip(polynomials[:27], state[:27], strict=True):
        row.append((x.lo, x.hi))
    polynomials[27].append((one, one))
    polynomials[28].append((0, 0))
    for k in range(degree):
        for j in range(gf.N, len(nodes)):
            op, *args = nodes[j]
            if op == "constant":
                c = args[0]
                v = (0, 0) if k else (c.lo, c.hi)
            elif op == "add":
                x, y = args
                a, b = polynomials[x][k]
                c, d = polynomials[y][k]
                v = (a + c, b + d)
            elif op == "scale":
                x, g = args
                v = _mul(polynomials[x][k], (g.lo, g.hi), bits)
            elif op == "mul":
                x, y = args
                v = _convolve(polynomials[x], polynomials[y], k, bits)
            else:
                raise ValueError("Invalid field operation")
            polynomials[j].append(v)
        for i, j in enumerate(out):
            a, b = polynomials[j][k]
            polynomials[i].append((a // (k + 1), -((-b) // (k + 1))))
    return polynomials


def _tighten(data, polynomials, d, degree, coarse):
    """Induct directly on the field's high-order terms at the actual width.

    The input bound includes coefficient p and a trial tail above p. Propagate
    through the graph keeping only terms of degree >= p in the tail bucket.
    An accepted result controls the differentiated error as well.
    """
    nodes, out = gf.graph(data.coeff)
    b = data.bits
    weights = [
        [-((-max(-lo, hi)) >> (d * k)) for k, (lo, hi) in enumerate(row)]
        for row in polynomials
    ]
    total = [sum(w[:degree]) for w in weights]
    cross = {}
    for j in range(gf.N, len(nodes)):
        if nodes[j][0] != "mul":
            continue
        _, x, y = nodes[j]
        a, c = weights[x], weights[y]
        v = suffix = 0
        for k in range(1, degree):
            suffix += c[degree - k]
            v += a[k] * suffix
        cross[j] = v

    def needed(r):
        t = [w[degree] + r for w in weights[: gf.N]]
        for j in range(gf.N, len(nodes)):
            op, *args = nodes[j]
            if op == "constant":
                z = 0
            elif op == "add":
                x, y = args
                z = t[x] + t[y]
            elif op == "scale":
                x, c = args
                z = -((-t[x] * max(-c.lo, c.hi)) >> b)
            elif op == "mul":
                x, y = args
                top = cross[j] + t[x] * (total[y] + t[y]) + total[x] * t[y]
                z = -((-top) >> b)
            else:
                raise ValueError("Invalid field operation")
            t.append(z)
        return -((-max(t[j] for j in out)) // ((degree + 1) << d))

    base = max(1, needed(0))
    for u in (2 * base, 16 * base):
        if u < coarse and needed(u) <= u:
            return u
    return coarse


def _bound(data, sizes):
    """Evaluate the graph with absolute coefficients and no cancellations."""
    nodes, out = gf.graph(data.coeff)
    bits = data.bits
    values = list(sizes)
    for j in range(gf.N, len(nodes)):
        op, *args = nodes[j]
        if op == "constant":
            c = args[0]
            v = max(-c.lo, c.hi)
        elif op == "add":
            x, y = args
            v = values[x] + values[y]
        elif op == "scale":
            x, g = args
            v = -((-values[x] * max(-g.lo, g.hi)) >> bits)
        elif op == "mul":
            x, y = args
            v = -((-values[x] * values[y]) >> bits)
        else:
            raise ValueError("Invalid field operation")
        values.append(v)
    return tuple(values[j] for j in out)


def _choose(data, rows, minimum_exponent=1):
    """Test |2h| F#(prefix at 2|h| + r) <= (degree+1) r."""
    if type(minimum_exponent) is not int or minimum_exponent < 1:
        raise ValueError("A dyadic step of magnitude at most 1/2 is required")
    one = 1 << data.bits
    degree = len(rows[0]) - 1
    safe = max(_bound(data, [2 * one] * gf.N))
    max_exp = max(minimum_exponent, 6 + max(0, safe.bit_length() - data.bits))
    for exponent in range(minimum_exponent, max_exp + 1):
        d = exponent - 1
        bound = [
            sum(-((-max(-x, y)) >> (d * k)) for k, (x, y) in enumerate(p)) for p in rows
        ]
        if max(bound) > 4 * one:
            continue
        for r in (one >> 6, one >> 9, one >> 3, one >> 1):
            limit = (degree + 1) * r << d
            if max(_bound(data, [v + r for v in bound])) <= limit:
                return exponent, r
    raise UnverifiedStep("No analytic tail bound at the current precision")


@dataclass(frozen=True)
class SeriesCell:
    bits: int
    width: F
    coefficients: tuple
    radii: tuple
    analytic_budget: int

    def box(self, left=0, right=1):
        return tuple(
            _horner(p, r, self.bits, left, right)
            for p, r in zip(self.coefficients, self.radii, strict=True)
        )

    def clock(self, x):
        return _horner(self.coefficients[-1], self.radii[-1], self.bits, x, x)

    def endpoint(self):
        return self.box(1, 1)


def cell(data, state, degree, sign=1, *, minimum_exponent=1):
    """Use a valid enclosure of the same solution, typically the last endpoint."""
    if type(degree) is not int or degree < 1 or sign not in (-1, 1):
        raise ValueError("Expected positive degree and unit direction")
    bits = data.bits
    if len(state) != gf.N or any(v.bits != bits for v in state):
        raise ValueError("State precision mismatch")
    if max(max(-v.lo, v.hi) for v in state[:27]) > 2 << bits:
        raise UnverifiedStep("Insufficient core precision")
    if state[-2].lo <= 0:
        raise UnverifiedStep("Unresolved starting scale")
    polynomials = _coefficients(data, state, degree)
    rows = polynomials[: gf.N]
    d, r = _choose(data, rows, minimum_exponent)
    allowed = -((-r) >> (degree + 1))
    r = _tighten(data, polynomials, d, degree, allowed)
    # A smaller cell can save a whole refinement pass. The coarse
    # certificate still applies and scales by at least 2^(-degree-1).
    target = max(1 << 76, max(v.hi - v.lo for v in state[:27]) >> 14)
    for _ in range(2):
        if r <= target:
            break
        d += 1
        allowed = -((-r) >> (degree + 1))
        r = _tighten(data, polynomials, d, degree, allowed)
    a, t = state[-2:]
    scale = data.C * a * a * a
    unit = I.point(1, bits)
    coefficients = []
    radii = []
    for i, row in enumerate(rows):
        factor = unit if i < 27 else a if i == 27 else scale
        error = -((-r * factor.hi) >> bits)
        poly = []
        for k, (lo, hi) in enumerate(row):
            if sign < 0 and k % 2:
                lo, hi = -hi, -lo
            z = I(lo >> (d * k), -((-hi) >> (d * k)), bits) * factor
            if not k and i == 28:
                z += t
            center = (z.lo + z.hi) // 2
            poly.append(center)
            error += z.hi - center
        coefficients.append(tuple(poly))
        radii.append(error)
    return SeriesCell(bits, F(sign, 1 << d), tuple(coefficients), tuple(radii), r)


def chain(data, sign, target, degree, limit):
    """Consecutive cells from the start. Target is positive elapsed time."""
    if sign not in (-1, 1) or target < 0:
        raise ValueError("Need direction and nonnegative duration")
    if target == 0:
        return ()
    steps = []
    y = data.state
    for _ in range(limit):
        step = cell(data, y, degree, sign)
        steps.append(step)
        y = step.endpoint()
        if (y[-1] * sign).lower > target:
            return tuple(steps)
        if max(max(abs(v.lo), abs(v.hi)) for v in y[:27]) > 2 << data.bits:
            raise UnverifiedStep("Core uncertainty exceeds guard")
    raise UnverifiedStep("Increase the series cell budget")

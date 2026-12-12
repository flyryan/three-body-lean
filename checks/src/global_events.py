"""Isolate strict pair-distance minima on a certified forward chain.

Close roots of opposite sign, boundary equalities and flat extrema require
extra work. An unresolved interval raises UnverifiedStep. A chain of exact
solutions on the stated initial box is the only input to root isolation.
"""

from dataclasses import dataclass
from fractions import Fraction as F

from .global_flow import (
    EDGES,
    OTHERS,
    Q,
    apply,
    blocks,
    dot,
    field,
    multiply,
    norm2,
    vector_sum,
)
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


def distance(y, i):
    return y[-2].square() * norm2(y[4 * i : 4 * i + 4])


def radial(data, y, i, *, slope=False):
    """r_i'/(2 a^2 d_i), or its s derivative. Both are polynomials."""
    U, V, *_ = blocks(y)
    j, k = OTHERS[i]
    g = data.coeff[3:6]
    rj, rk = norm2(U[j]), norm2(U[k])
    Zj, Zk = apply(U[j], V[j]), apply(U[k], V[k])
    B = vector_sum((multiply(2 * g[k] * rk, Zj), multiply(2 * g[j] * rj, Zk)))
    if not slope:
        return 2 * rj * rk * dot(U[i], V[i]) + dot(Q(U[i]), B)
    u, v, *_ = blocks(field(y, data.coeff))
    drj, drk = 2 * dot(U[j], u[j]), 2 * dot(U[k], u[k])

    def dz(t):
        return vector_sum((apply(u[t], V[t]), apply(U[t], v[t])))

    db = vector_sum(
        (
            multiply(2 * g[k] * drk, Zj),
            multiply(2 * g[k] * rk, dz(j)),
            multiply(2 * g[j] * drj, Zk),
            multiply(2 * g[j] * rj, dz(k)),
        )
    )
    return (
        2 * (drj * rk + rj * drk) * dot(U[i], V[i])
        + 2 * rj * rk * (dot(u[i], V[i]) + dot(U[i], v[i]))
        + 2 * dot(apply(U[i], u[i]), B)
        + dot(Q(U[i]), db)
    )


@dataclass(frozen=True)
class Minimum:
    pair: tuple
    time: I
    distance: I
    slope: I
    cell: int
    left: F
    right: F


def minima(data, steps, target, cutoff, *, rounds=60, max_depth=20, point_bound=None):
    """Certify every strict minimum under cutoff on (0,target).

    The caller supplies the consecutive chain from integrate(data,...)
    starting at t=0. All interval comparisons that discard a cell are strict.
    If used, point_bound(n,i,z) must enclose the same radial polynomial
    on the input set at the specified cell fraction, retaining correlations.
    """
    target, cutoff = _rational(target), _rational(cutoff)
    if min(target, cutoff) <= 0 or min(rounds, max_depth) < 0:
        raise ValueError("Need a positive horizon and cutoff and nonnegative depths")
    if (
        not steps
        or any(s.width <= 0 or s.bits != data.bits for s in steps)
        or steps[-1].clock(1).lower <= target
    ):
        raise UnverifiedStep("A forward chain beyond the target is required")
    # The first interval includes the exact t=0 from prepare. Do not rely on
    # an approximate root at either physical endpoint to decide membership.
    if not steps[0].clock(0).contains(0):
        raise UnverifiedStep("Chain must start at zero")
    events = []
    cells = probes = 0

    def visit(i, n, left, right, depth):
        nonlocal cells, probes
        cells += 1
        step = steps[n]
        y = step.box(left, right)
        if y[-1].lower > target or distance(y, i).lower > cutoff:
            return
        g = radial(data, y, i)
        if g.hi < 0 or g.lo > 0:
            return
        dg = radial(data, y, i, slope=True)
        if dg.hi < 0:
            return

        def at(t):
            nonlocal probes
            probes += 1
            u = radial(data, step.box(t, t), i)
            if point_bound is not None and u.lo <= 0 <= u.hi:
                v = point_bound(n, i, t)
                u._check(v)
                return I(max(u.lo, v.lo), min(u.hi, v.hi), u.bits)
            return u

        if dg.lo > 0:
            first, last = at(left), at(right)
            if first.lo > 0 or last.hi < 0:
                return
            if first.hi < 0 and last.lo > 0:
                for _ in range(rounds):
                    mid = (left + right) / 2
                    value = at(mid)
                    if value.hi < 0:
                        left = mid
                    elif value.lo > 0:
                        right = mid
                    else:
                        break
                root = step.box(left, right)
                t, r = root[-1], distance(root, i)
                if t.lower > target or r.lower > cutoff:
                    return
                if t.lower <= 0 or t.upper >= target or r.upper >= cutoff:
                    raise UnverifiedStep("Cutoff or endpoint is unresolved")
                events.append(
                    Minimum(tuple(sorted(EDGES[i])), t, r, dg, n, left, right)
                )
                return
            raise UnverifiedStep("Minimum on or too close to a subdivision boundary")
        if depth >= max_depth:
            raise UnverifiedStep("Unresolved radial slope")
        mid = (left + right) / 2
        visit(i, n, left, mid, depth + 1)
        visit(i, n, mid, right, depth + 1)

    for n in range(len(steps)):
        for i in range(3):
            visit(i, n, F(0), F(1), 0)
    events.sort(key=lambda e: e.time.lower)
    if any(a.time.upper >= b.time.lower for a, b in zip(events, events[1:])):
        raise UnverifiedStep("Order of events unresolved")
    return tuple(events), cells, probes

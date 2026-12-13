"""Propose ordered rational time windows, distances and all-pair separators.

This reader proposes event times from the supplied position polynomials.
The mathematical tests on an output list are Newton.count, Newton.splits
and Newton.verify in Lean, using the original masses and initial conditions.
No root of the Newton equations is assumed known.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from flint import fmpz_poly as Poly

PAIRS = (("12", 0, 1), ("23", 1, 2), ("13", 0, 2))
THRESHOLD = F(3, 5)


def panels(file):
    t = F(0)
    with Path(file).open() as f:
        for idx, line in enumerate(f):
            k, h, d, q, v = line.split()
            S = 1 << int(k)
            h = F(h)
            if h <= 0:
                raise ValueError(f"panel {idx} has nonpositive step")
            p = [Poly(list(map(int, next(f).split()))) for _ in range(9)]
            for _ in range(3):
                next(f)  # independent count proposal ignores the auxiliary forces
            yield idx, t, h, S, int(d), int(q), int(v), p
            t += h


def cost(p):
    return sum(abs(int(c)) for c in p.coeffs())


def low(p):
    return int(p[0]) + abs(int(p[0])) - cost(p)


def cap(xs):
    return sum(map(cost, xs))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def bound(p, u):
    """Integer outward Horner evaluation, 0 <= u <= 1."""
    n, d = u.numerator, u.denominator
    if n < 0 or n > d:
        raise ArithmeticError("outside panel")
    lo = hi = 0
    for c in reversed(p.coeffs()):
        lo = int(c) + lo * n // d
        hi = int(c) - (-hi * n // d)
    return lo, hi


def propose(g, t, h, S, digits):
    # Deterministic, fixed-point bisection of the fitted radial product.
    # Its result proposes the center only. Both margins are checked below.
    bits = (10**digits).bit_length() + 48
    shift = max(0, 2 * (S.bit_length() - 1) - bits - 24)
    coeff = [int(c) >> shift for c in reversed(g.coeffs())]
    m, n = 0, 1 << bits
    while m + 1 < n:
        q = (m + n) // 2
        acc = 0
        for c in coeff:
            acc = c + ((acc * q) >> bits)
        if acc < 0:
            m = q
        else:
            n = q
    return round((t + h * F(m + n, 2 << bits)) * 10**digits)


def event(panel, pair, tp, dp, radius):
    idx, t, h, S, _, q, v, p = panel
    label, a, b = pair
    gap = [p[3 * b + j] - p[3 * a + j] for j in range(3)]
    qq = dot(gap, gap)
    if 25 * low(qq) >= (3 * S + 10 * q) ** 2:
        return "far"
    first = [p.derivative() for p in gap]
    g = dot(gap, first)
    dx, dv = 2 * q, 2 * h * v
    R, V = cap(gap), cap(first)
    eg = dx * V + dv * (R + dx)
    if low(g) > eg or low(-g) > eg:
        return "signed"
    accel = [a.derivative() for a in first]
    j = dot(first, first) + dot(gap, accel)
    ej = dv * (2 * V + dv) + dx * cap(accel) + dv * (R + dx)
    if low(j) <= ej:
        raise ArithmeticError(
            f"panel {idx}, {label}, t={t} needs a finer step (curvature)"
        )
    if int(g[0]) > eg or int(g(1)) < -eg:
        return "rising"
    tc = propose(g, t, h, S, tp)
    left, right = F(tc - 1, 10**tp), F(tc + 1, 10**tp)
    u, z = (left - t) / h, (right - t) / h
    if not 0 < u < z < 1:
        raise ArithmeticError(f"panel {idx}: root not interior, refine step")
    if not bound(g, u)[1] < -eg or not bound(g, z)[0] > eg:
        raise ArithmeticError(f"panel {idx}: time precision or angular margin")
    l2, r2 = bound(qq, u)
    # Nearest distance tick at the lower time bound.
    zoom = 10**dp
    dc = (isqrt(2 * (l2 + r2) * zoom**2 // (S * S)) + 1) // 2
    lower, upper = F(dc - radius, zoom), F(dc + radius, zoom)
    err = F(dx, S) + (z - u) * F(V, S)
    if not (
        0 < lower
        and upper < THRESHOLD
        and err < upper
        and ((lower + err) * S) ** 2 < l2
        and r2 < ((upper - err) * S) ** 2
    ):
        raise ArithmeticError(
            f"panel {idx}: clearance or distance margin, increase time digits or radius"
        )
    return (label, left, right, lower, upper)


def scan(file, tp=34, dp=33, radius=1000):
    if tp < 1 or dp < 1 or radius < 1:
        raise ValueError("precision")
    totals = Counter()
    reports = []
    cuts = [F(0)]
    free = None
    t_end = F(0)
    for panel in panels(file):
        idx, t, h, S, d, _q, _v, _p = panel
        gap = F(d, S)
        t_end = t + h
        if idx == 0 and gap < THRESHOLD:
            raise ArithmeticError("uncertified start separator")
        if gap >= THRESHOLD and (free is None or gap > free[0]):
            free = (gap, t + h / 2)
        hits = []
        for pair in PAIRS:
            test = event(panel, pair, tp, dp, radius)
            if isinstance(test, str):
                totals[test] += 1
            else:
                hits.append(test)
                totals["hit"] += 1
        if hits:
            if len(hits) != 1:
                raise ArithmeticError(f"two hits in panel {idx}")
            if reports:
                if free is None:
                    raise ArithmeticError(f"missing separator before panel {idx}")
                cuts.append(free[1])
            reports.append(hits[0])
            print("candidate", idx, *hits[0], flush=True)
            free = None
    if not reports or gap < THRESHOLD:
        raise ArithmeticError("absent visits or missing end separator")
    cuts.append(t_end)
    print("summary", idx + 1, "steps", str(totals), flush=True)
    return reports, cuts


def write(file, reports, cuts):
    with Path(file).open("w") as f:
        print(len(reports), cuts[-1], file=f)
        print(*cuts, file=f)
        for r in reports:
            print(*r, file=f)


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("witness")
    a.add_argument("--out", required=True)
    a.add_argument("--time", type=int, default=34, help="time radius 10^(-time)")
    a.add_argument("--distance", type=int, default=33)
    a.add_argument(
        "--radius",
        type=int,
        default=1000,
        help="distance radius in final decimal places",
    )
    args = a.parse_args()
    if Path(args.out).resolve() == Path(args.witness).resolve():
        raise ValueError("distinct output path required")
    write(args.out, *scan(args.witness, args.time, args.distance, args.radius))

"""Generate conservative time and distance brackets from panel uncertainties.

Proposals only. Searches for strict radial signs on dyadic subdivisions. The
independent validator rechecks all curvature, sign and distance conditions.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

import newton_propose as np


def isolate(before, after, bits):
    m = 1 << bits
    if not before(F(0)) or not after(F(1)):
        raise ArithmeticError("root bracket")
    lo, hi = 0, m
    while lo + 1 < hi:
        j = (lo + hi) // 2
        if before(F(j, m)):
            lo = j
        else:
            hi = j
    l = lo
    lo, hi = 0, m
    while lo + 1 < hi:
        j = (lo + hi) // 2
        if after(F(j, m)):
            hi = j
        else:
            lo = j
    r = hi
    if not 0 < l < r < m:
        raise ArithmeticError(
            "crossing near panel endpoint, increase --bits or inspect margins"
        )
    return F(l, m), F(r, m)


def inspect(panel, pair, bits):
    _idx, t, h, S, d, q, v, p = panel
    label, a, b = pair
    if 5 * d > 3 * S:
        return "outside", None
    gap = [p[3 * b + i] - p[3 * a + i] for i in range(3)]
    qq = np.dot(gap, gap)
    up, lo = 3 * S + 10 * q, 3 * S - 10 * q
    if 25 * np.low(qq) > up**2:
        return "outside", None
    first = [z.derivative() for z in gap]
    g = np.dot(gap, first)
    dx, dv = 2 * q, 2 * h * v
    R, V = np.cap(gap), np.cap(first)
    eg = dx * V + dv * (R + dx)
    rising = np.low(g) > eg
    falling = np.low(-g) > eg

    def test(x):
        low, high = np.bound(qq, x)
        return 1 if 25 * low > up**2 else -1 if lo > 0 and 25 * high < lo**2 else 0

    edge = None
    if lo <= 0 or 25 * np.cost(qq) >= lo**2:
        if not (rising or falling):
            raise ArithmeticError(
                "threshold cannot be excluded with radial slope uncertain"
            )
        l, r = test(F(0)), test(F(1))
        if not l or not r:
            raise ArithmeticError("threshold straddles a panel endpoint")
        if l != r:
            left, right = isolate(lambda x: test(x) == l, lambda x: test(x) == r, bits)
            edge = ("in" if falling else "out", label, t + h * left, t + h * right)
    if rising or falling:
        return "signed", edge
    accel = [z.derivative() for z in first]
    j = np.dot(first, first) + np.dot(gap, accel)
    ej = dv * (2 * V + dv) + dx * np.cap(accel) + dv * (R + dx)
    if np.low(j) <= ej:
        raise ArithmeticError("radial curvature")
    if int(g[0]) > eg or int(g(1)) < -eg:
        return "rising", edge
    if not int(g[0]) < -eg or not int(g(1)) > eg:
        raise ArithmeticError("minimum straddles a panel endpoint")
    u, z = isolate(
        lambda x: np.bound(g, x)[1] < -eg, lambda x: np.bound(g, x)[0] > eg, bits
    )
    l2, r2 = np.bound(qq, u)
    err = F(dx, S) + (z - u) * F(V, S)
    if l2 <= 0:
        raise ArithmeticError("invalid lower bound")
    lower = F(isqrt(l2) - 1, S) - err
    upper = F(isqrt(r2) + 1, S) + err
    if not (
        0 < lower
        and upper < np.THRESHOLD
        and err < upper
        and ((lower + err) * S) ** 2 < l2
        and r2 < ((upper - err) * S) ** 2
    ):
        raise ArithmeticError("distance margin")
    return (label, t + h * u, t + h * z, lower, upper), edge


def run(name, bits):
    if not 4 <= bits <= 512:
        raise ValueError("bits")
    reports = []
    cuts = [F(0)]
    crossings = []
    totals = Counter()
    free = None
    for panel in np.panels(name + ".wtn"):
        idx, t, h, S, d, _, _, _ = panel
        gap = F(d, S)
        if idx == 0 and gap < np.THRESHOLD:
            raise ArithmeticError("missing initial separator")
        if gap >= np.THRESHOLD and (free is None or gap > free[0]):
            free = gap, t + h / 2
        for pair in np.PAIRS:
            try:
                event, edge = inspect(panel, pair, bits)
            except ArithmeticError as ex:
                raise ArithmeticError(
                    f"panel {idx}, pair {pair[0]}, time {float(t)}: {ex}"
                ) from ex
            if edge is not None:
                crossings.append(edge)
            if isinstance(event, str):
                totals[event] += 1
            else:
                if reports:
                    if free is None:
                        raise ArithmeticError("missing separator")
                    cuts.append(free[1])
                free = None
                reports.append(event)
                totals["hit"] += 1
    if not reports or gap < np.THRESHOLD or len(crossings) != 2 * len(reports):
        raise ArithmeticError("missing separator or crossing")
    cuts.append(t + h)
    ports = []
    crossings.sort(key=lambda x: x[2])
    for k, (label, l, r, x, y) in enumerate(reports):
        sign, a, e0, e1 = crossings[2 * k]
        back, b, z0, z1 = crossings[2 * k + 1]
        if not (
            sign == "in"
            and back == "out"
            and label == a == b
            and cuts[k] <= e0 < e1 <= l < r <= z0 < z1 <= cuts[k + 1]
        ):
            raise ArithmeticError(f"inconsistent visit {k + 1}")
        print(
            k + 1,
            label,
            "t",
            float((l + r) / 2),
            "min",
            float((x + y) / 2),
            "widths",
            *[format(float(v), ".3g") for v in (e1 - e0, r - l, y - x, z1 - z0)],
        )
        ports.append((e0, e1, z0, z1))
    np.write(name + ".visits", reports, cuts)
    with Path(name + ".ports").open("w") as f:
        for row in ports:
            print(*row, file=f)
    print(
        "proposals",
        len(reports),
        "crossings",
        len(crossings),
        "end",
        cuts[-1],
        dict(totals),
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("name")
    p.add_argument("--bits", type=int, default=64)
    run(**vars(p.parse_args()))

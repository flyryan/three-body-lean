"""Recompute the motion at opposite corners of the 22-input boxes.

Only the step lengths, polynomial degrees and grid precision come from
the nominal position file. All coefficients are regenerated from the
perturbed initial data and gravitational products. The numerical error
estimate here propagates scalar bounds, independently of the signed
response columns. These are tests at individual inputs.
"""

import argparse
from fractions import Fraction as F
from pathlib import Path
from time import monotonic

from newton_compare import PARAMETERS, check_terminal
from newton_disks import (
    PAIRS,
    V0,
    X0,
    M,
    P,
    Q,
    R,
    bound,
    compare_encounters,
    ctx,
    evaluate,
    events,
    invariants,
    pair_data,
    require,
)
from newton_fast import Jets

# Directions for G, the three masses, nine positions and nine velocities.
SIGNS = (1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1)


def corner(radius, side):
    e = F(side, 1 << radius)
    nominal = tuple(F(str(x)) for x in (1, *M, *X0, *V0))
    data = tuple(x + sign * e for x, sign in zip(nominal, SIGNS, strict=True))
    require(
        len(data) == 22
        and all(abs(y - x) == abs(e) for x, y in zip(nominal, data, strict=True)),
        "not a corner",
    )
    return data[0], data[1:4], data[4:13], data[13:]


def mesh(path):
    with Path(path).open("rb") as f:
        for header in f:
            k, h, *_ = header.split()
            size = len(f.readline().split())
            for _ in range(11):
                require(f.readline(), "incomplete panel")
            yield int(k), F(h.decode("ascii")), size - 1


def rebuild(path, g, m, x, u, min_bits=0):
    jets = Jets(0, products=True)
    try:
        for k, h, n in mesh(path):
            D = 1 << max(k + 24, min_bits)
            p, _ = jets(
                m, g, [int(r * D) for r in x], [int(r * D) for r in u], h, n + 10, D
            )
            x = [F(int(s(1)), D) for s in p]
            u = [F(int(s.derivative()(1)), D) / h for s in p]
            yield Q(str(h)), [P([R(int(c)) / D for c in s.coeffs()]) for s in p]
    finally:
        jets.close()


def trace(path, inputs, stop, count, floor, *, refinements, min_bits=0):
    """Recompute one trajectory from the inputs and locate all strict crossings and minima."""
    g, m, x, u = inputs
    t0 = monotonic()
    # Multiplying each mass by the common G gives exactly the acceleration
    # law for G=1. It multiplies each conserved quantity here by G.
    mu = tuple(Q(str(g * a)) for a in m)
    q0 = [R(Q(str(a))) for a in x]
    v0 = [R(Q(str(a))) for a in u]
    const = list(invariants(q0, v0, mu))
    found = []
    steps = bound(
        None,
        stop,
        path=rebuild(path, g, m, x, u, min_bits),
        masses=mu,
        position=q0,
        velocity=v0,
    )
    n = 0
    for n, step in enumerate(steps, 1):
        require(step.distance > floor, "clearance")
        for end in [0, 1]:
            vals = invariants(*evaluate(step, R(end)), mu)
            time = step.start + end * step.length
            for j, (a, b) in enumerate(zip(const, vals, strict=True)):
                # The first three sums follow the moving center of mass.
                # A perturbed launch need not have zero linear momentum.
                if j < 3:
                    a = a + time * const[j + 3]
                require(
                    (a - b).is_finite() and (a - b).contains(0),
                    f"conservation at step {n}, quantity {j}",
                )
        for pair in PAIRS:
            if n == 1 or n == count:
                require(
                    pair_data(step, pair, R(0 if n == 1 else 1))[0] > 0, "endpoints"
                )
            for kind in [0, 1]:
                found.extend(
                    events(
                        step,
                        pair,
                        kind,
                        masses=mu,
                        refinements=refinements,
                    )
                )
        if n % 200 == 0:
            print(
                n,
                "steps",
                len(found),
                "events",
                round(monotonic() - t0, 2),
                "seconds",
                flush=True,
            )
    require(n == count, "panel count")
    found.sort(key=lambda z: z[0].lower())
    expected = 7 if stop == 12 else 27
    require(len(found) == 3 * expected, "missing event")
    prev = 0
    for j, (t, pair, name, gap) in enumerate(found):
        require(
            prev < t < stop and name == ("enter", "min", "exit")[j % 3], "event order"
        )
        require(pair == found[j - j % 3][1], "pair changed")
        if name == "min":
            print(j // 3 + 1, t.str(50), gap.str(50))
        prev = t
    return found, step, 2 * n * len(const)


def verify(path, report, radius, side):
    budgets = PARAMETERS[radius]
    stop, count, floor, _, _ = budgets
    ctx.prec = 576 if stop == 12 else 1536
    ctx.cap = 2 * ctx.prec
    print(f"radius 2^-{radius} side {side}", flush=True)
    found, step, checks = trace(
        path,
        corner(radius, side),
        stop,
        count,
        floor,
        refinements=160 if radius == 144 else 118,
    )
    expected = 7 if stop == 12 else 27
    lines = Path(report).read_text().splitlines()
    require(len(lines) == 9 + 2 * expected, "wrong report length")
    check_terminal(step, lines, budgets)
    compare_encounters(found, report, None, stop)
    print(
        "PASS",
        count,
        "steps",
        len(found),
        "events",
        checks,
        "conservation tests",
        flush=True,
    )
    return found


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mesh", help="nominal high-precision file for the same final time")
    p.add_argument("report", help="tested family report from RunTwelve.lean")
    p.add_argument("--cube", type=int, required=True, choices=tuple(PARAMETERS))
    p.add_argument("--side", type=int, choices=(-1, 1))
    a = p.parse_args()
    if a.side is not None:
        verify(a.mesh, a.report, a.cube, a.side)
    else:
        left = verify(a.mesh, a.report, a.cube, -1)
        right = verify(a.mesh, a.report, a.cube, 1)
        j = 3 * (8 if a.cube == 62 else 4) + 1
        print("closest time difference", abs(left[j][0] - right[j][0]).str(12))
        print("closest distance difference", abs(left[j][3] - right[j][3]).str(12))

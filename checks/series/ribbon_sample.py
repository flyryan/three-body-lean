"""Check individual physical trajectories across the speed interval.

Regenerate the Taylor series separately at each selected input using
the scalar 478-step mesh. Enclose the ODE defects and isolate extrema
with interval arithmetic, then compare them with the fourteen formulas
exported from Lean. No bivariate witness or checked trajectory output
is read. This is an independent test on a finite set of inputs.
"""

import argparse
from fractions import Fraction as F

from newton_corners import SIGNS, trace
from newton_disks import Q, R, ctx, require
from newton_witness import seven
from ribbon_grid import rows


def inputs(multiplier, side):
    mass, g, q, v = seven()
    z = F(side, 1 << 256)
    exact = (g, *mass, *q, *(multiplier * vi for vi in v))
    moved = tuple(F(t) + s * z for t, s in zip(exact, SIGNS, strict=True))
    return moved[0], moved[1:4], moved[4:13], moved[13:]


def ratio(a, c, r, x):
    # Evaluate by exact integer powers of the rational x, independently
    # of the Horner form used in the proof.
    b = sum(F(k) * x**i for i, k in enumerate(c))
    z = abs(a * 2**96 - Q(str(b))) / r
    require(z.is_finite() and z < 1, "missed prediction interval")
    return z


def run(mesh, table, multiplier, side):
    require(
        abs(multiplier) <= 2 and side in (-1, 0, 1), "sample outside the proved family"
    )
    ctx.prec = 768
    ctx.cap = 1536
    print("multiplier", multiplier, "corner", side, flush=True)
    found, _, count = trace(
        mesh,
        inputs(multiplier, side),
        12,
        478,
        R(Q(1, 128)),
        refinements=174,
        min_bits=544,
    )
    cuts = (0, F(5, 2), F(7, 2), F(43, 8), 8, F(75, 8), F(87, 8), 12)
    ratios = []
    for i, (label, et, ed, ts, ds) in enumerate(rows(table)):
        t, pair, kind, d = found[3 * i + 1]
        require(
            pair == ((1, 2) if label == 23 else (0, 2)) and kind == "min",
            "wrong minimum",
        )
        require(
            Q(str(cuts[i])) < found[3 * i][0]
            and found[3 * i + 2][0] < Q(str(cuts[i + 1])),
            "separator",
        )
        ratios.extend(
            [ratio(t, ts, et, multiplier / 2), ratio(d, ds, ed, multiplier / 2)]
        )
        if i != 4:
            require(d > found[13][3], "closer than pass five")
    peak = max(float(v.upper()) for v in ratios)
    print(
        f"PASS {len(found)} events, {count} conservation checks, {len(ratios)} predictions, largest fraction {peak:.12g}",
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mesh")
    p.add_argument("table")
    p.add_argument("--sample", nargs=2, action="append", metavar=("MULTIPLIER", "SIDE"))
    a = p.parse_args()
    tests = a.sample or [
        (-2, 0),
        (-1, 0),
        (0, 0),
        (1, 0),
        (2, 0),
        ("-2", -1),
        ("17/29", 1),
        (2, 1),
    ]
    for multiplier, side in tests:
        run(a.mesh, a.table, F(multiplier), int(side))

"""Compare a signed transport report with a different nominal approximation.

The reference is a high-precision position file for the unperturbed motion.
Only the nominal trajectory is recomputed here. The uniform assertion for
the full set of real perturbations comes from the Lean implication.
"""

import argparse
from pathlib import Path

from newton_disks import Q, R, compare_encounters, match_all, mismatch, observe, require

# Final time, panels, smallest allowed gap, terminal position and velocity budgets.
PARAMETERS = {
    41: (12, 478, Q(841, 100000), Q(1, 1000), Q(1, 500)),
    144: (12, 478, Q(841, 100000), Q(1, 10**36), Q(1, 10**36)),
    62: (49, 1888, Q(1, 2500), Q(1, 1000), Q(1, 500)),
}


def check_terminal(last, lines, budgets):
    stop, steps, floor, pos, vel = budgets
    tag, count, t, eq, ev, rows = lines[0].split()
    require(
        tag == "end" and int(count) == steps and Q(t) == stop and int(rows) > 0,
        "time or panel count",
    )
    tag, gap, qmax, vmax = lines[1].split()
    require(
        tag == "global" and Q(gap) >= floor and Q(qmax) >= Q(eq) and Q(vmax) >= Q(ev),
        "separation or maxima",
    )
    for k, (polys, rad, tolerance, bound) in enumerate(
        [(last.p, last.dq, Q(eq), pos), (last.v, last.dv, Q(ev), vel)]
    ):
        require(0 < tolerance < bound, "error allowance")
        center = [R(Q(t)) for row in lines[2 + 3 * k : 5 + 3 * k] for t in row.split()]
        require(len(center) == 9, "expected nine components")
        baseline = [p(1) for p in polys]
        require(mismatch(baseline, center) + rad < tolerance, "wrong endpoint")
        for j in range(9):
            altered = center.copy()
            altered[j] += 3 * R(tolerance)
            require(mismatch(baseline, altered) > tolerance, "altered endpoint")
    print(
        "PASS recomputed endpoint in both output balls, 18 altered coordinates rejected"
    )


def compare(original, summary, cases):
    stops = {PARAMETERS[int(c[0])][0] for c in cases}
    require(len(stops) == 1, "compare runs of equal duration")
    stop = stops.pop()
    found, last = observe(
        original, summary, 576 if stop == 12 else 1536, stop, return_last=True
    )
    match_all(found[:21])
    compare_encounters(found, summary, None, stop)
    for exp, path, proposals in cases:
        print("Testing input radius 2^-" + exp)
        limits = PARAMETERS[int(exp)]
        lines = Path(path).read_text().splitlines()
        require(len(lines) == 9 + 2 * (len(found) // 3), "missing output fields")
        check_terminal(last, lines, limits)
        compare_encounters(
            found, path, proposals + ".visits", stop, proposals + ".ports"
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "original",
        help="nominal trajectory file from a separate, higher precision calculation",
    )
    p.add_argument("summary", help="corresponding nominal Lean report")
    p.add_argument(
        "--case",
        required=True,
        action="append",
        nargs=3,
        metavar=("EXPONENT", "REPORT", "PREFIX"),
        help="exponent of 2 in reciprocal radius, transport report, path stem of .visits and .ports",
    )
    args = p.parse_args()
    compare(args.original, args.summary, args.case)

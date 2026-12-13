"""Reproduce all exact tests for the real recurrence and binary readout.

These tests use exact rational arithmetic and outward decimal rounding.
They implement the formulas independently of the Lean source.
"""

import argparse
import json
from pathlib import Path

import flint
from cases import examples
from equations import field, require
from flint import fmpq as Q
from physical import check_physics, enclose_contact
from recurrence import convolution, exact_agreement, weights


def outward(pair, digits=60):
    def one(x, up):
        s = 10**digits
        q = int(x.p) * s
        r = -((-q) // int(x.q)) if up else q // int(x.q)
        value = Q(r, s)
        require(value >= x if up else value <= x, "rounding")
        if r == 0:
            return "0"
        y = str(abs(r)).rjust(digits + 1, "0")
        return ("-" if r < 0 else "") + y[:-digits] + "." + y[-digits:]

    return [one(pair[0], False), one(pair[1], True)]


def check(ex, order, degree):
    ref = exact_agreement(ex, order)
    data = ex.system
    rows = convolution(ex, degree, rhs=field)
    require(rows[: order + 1] == ref, "convolution mismatch")
    lead = check_physics(ex, rows)
    controls = 0

    def must_fail(test):
        nonlocal controls
        try:
            test()
        except ArithmeticError:
            controls += 1
        else:
            raise ArithmeticError("undetected mutation")

    # An omitted lag term, a reversed time sign and a displaced root must
    # all be detected. The mutants are excluded from reported enclosures.
    mutated_series = rows.copy()
    mutated_series[3] = tuple(c - d / 3 for c, d in zip(rows[3], rows[1], strict=True))
    must_fail(lambda: check_physics(ex, mutated_series))
    mutated_series = [row[:24] + (-row[24], row[25]) for row in rows]
    must_fail(lambda: check_physics(ex, mutated_series))
    mutated_series = rows.copy()
    mutated_series[2] = (rows[2][0] + 1,) + rows[2][1:]
    must_fail(lambda: check_physics(ex, mutated_series))
    out = {
        "label": ex.label,
        "masses": list(map(str, data.m)),
        "gravity": str(data.G),
        "energy": str(data.e),
        "width": str(data.width),
        "initial_26": list(map(str, ex.initial)),
        "exact_coefficients_agree": 26 * (order + 1),
        "exact_negative_controls": controls,
        "order_checked_newton": degree - 2,
        "order_checked_constraints": degree,
        "order_checked_clock": degree - 1,
    }
    if lead is not None:
        out["leading_gap_cubed_over_time_squared"] = str(lead[0])
        out["directed_unit_ray"] = list(map(str, lead[1]))
        out["enclosures"] = []
        for z in (-Q(1, 256), Q(0), Q(1, 256)):
            R, T, d = enclose_contact(ex, rows, z)
            out["enclosures"].append(
                {
                    "disk_coordinate": str(z),
                    "normalized_tail": str(R),
                    "time": outward(T),
                    "gap": outward(d),
                }
            )
    print(
        f"{ex.label}  order {degree}  exact agreements {26 * (order + 1)}  "
        f"controls {controls}  width {data.width}",
        flush=True,
    )
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--order", type=int, default=8)
    ap.add_argument("--degree", type=int, default=25)
    ap.add_argument("--output", type=Path, help="write the exact test report as JSON")
    args = ap.parse_args()
    require(3 <= args.order <= args.degree and args.degree >= 22, "invalid degrees")
    report = {
        "implementation": "python-flint " + flint.__version__,
        "interpolation_degree": args.order,
        "series_degree": args.degree,
        "moments_verified": sum(len(weights(n)) for n in range(args.order)),
        "examples": [check(ex, args.order, args.degree) for ex in examples()],
    }
    if args.output is not None:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print("All exact tests passed.")


if __name__ == "__main__":
    main()

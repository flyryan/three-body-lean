"""Change the grid, nominal and variational orders, and integer scale.

These tests compare both endpoint boxes to the Lean results and
verify intersections of the two endpoint boxes in exact rational arithmetic.
"""

import argparse
import json
from fractions import Fraction as F
from pathlib import Path
from time import process_time

import run as b


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def rerun(bits, order, tangent, step, save):
    b.BITS = bits
    b.S = S = 1 << bits
    b.N = order
    b.M = tangent
    b.STEP = step
    end = {}
    endpoint = b.endpoint

    def save_endpoint(q, v, *args):
        eq, ev = endpoint(q, v, *args)
        end.update(q=q, v=v, eq=eq, ev=ev)
        return eq, ev

    b.endpoint = save_endpoint
    tic = process_time()
    n, floor, _, _ = b.check()
    end.update(n=n, S=S, t=72 * S, floor=floor)
    print(n, "panels in", round(process_time() - tic, 2), "CPU seconds", flush=True)
    print(
        "floor",
        F(floor, S),
        "position error",
        float(F(end["eq"], S)),
        "speed error",
        float(F(end["ev"], S)),
        flush=True,
    )
    if save:
        Path(save).write_text(json.dumps(end))
    return end


def compare(f, g):
    check(f["n"] != g["n"], "grid did not change")
    for d in f, g:
        check(
            d["t"] == 72 * d["S"] and d["floor"] * 2500 >= d["S"],
            "horizon and clearance",
        )
    for name in ["q", "v"]:
        for i, (a, c) in enumerate(zip(f[name], g[name], strict=True)):
            err = F(f["e" + name], f["S"]) + F(g["e" + name], g["S"])
            gap = abs(F(a, f["S"]) - F(c, g["S"]))
            check(gap <= err, "different centers disjoint")
            print(name, i, "center gap / radius sum", float(gap / err))
    print("PASS", f["n"], g["n"], flush=True)


def check_lean(file, *data):
    # Read printed endpoint after the three header lines from BurrauRun.
    lines = Path(file).read_text().splitlines()
    check(
        len(lines) == 9 and lines[0].startswith("accepted ") and " to 72," in lines[0],
        "Lean acceptance",
    )
    err = list(map(F, lines[2].split()[1:]))
    for k, name in enumerate(["q", "v"]):
        A, B, C = [list(map(F, x.split())) for x in lines[3 + 3 * k : 6 + 3 * k]]
        check(A[2] == B[2] == C[2] == 0, "planarity")
        z = [j - i for u in (B, C) for i, j in zip(A[:2], u[:2])]
        for d in data:
            ratio = max(
                abs(c - F(a, d["S"])) / (2 * err[k] + F(d["e" + name], d["S"]))
                for a, c in zip(d[name], z, strict=True)
            )
            check(ratio <= 1, "Lean mismatch")
            print("Lean intervals overlap", name, d["n"], float(ratio))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--first", default="fullportable.json")
    ap.add_argument("--second", default="sharper.json")
    ap.add_argument("--make", action="store_true")
    ap.add_argument("--lean")
    args = ap.parse_args()
    if args.make:
        rerun(192, 82, 18, 1024, args.second)
    a, b = [json.loads(Path(s).read_text()) for s in [args.first, args.second]]
    compare(a, b)
    if args.lean:
        check_lean(args.lean, a, b)


if __name__ == "__main__":
    main()

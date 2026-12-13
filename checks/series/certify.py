"""A separate implementation of the physical-time certificate.

Shift the origin in the disk, so a designated binary occurs strictly in
the future of an ordinary start. The sign search receives the shifted
series and a target time. It never receives the collision argument.
"""

import argparse
import json
from pathlib import Path

from cases import examples
from equations import add, dot, field, hopf, parts, require, scale, sub
from flint import arb as R
from flint import arb_series as S
from flint import ctx
from flint import fmpq as Q
from recurrence import horner

TERMS = 72
PRECISION = 640


def radius(q, N):
    return 3 * q**N / (1 - q)


def jets(data, state, N):
    rows = [state]
    delta = R(data.width)
    for m in range(N - 1):
        ctx.cap = m + 1
        values = field(data, tuple(S(list(col)) for col in zip(*rows, strict=True)))
        require(all(x.prec > m for x in values), "insufficient power series precision")
        lag = max(m - 1, 0)
        rows.append(
            tuple(
                (lag * b + delta * x[m]) / (m + 1)
                for x, b in zip(values, rows[lag], strict=True)
            )
        )
    return rows


def coordinates(data, v):
    roots, _, _, h = parts(v)
    q2 = scale(1 / (h * h), hopf(roots[0]))
    q3 = scale(-1 / (h * h), hopf(roots[2]))
    c = scale(1 / sum(data.m), add(scale(data.m[1], q2), scale(data.m[2], q3)))
    return scale(-1, c), sub(q2, c), sub(q3, c)


def distance(q, i):
    b = sub(q[i], q[(i + 1) % 3])
    return dot(b, b).sqrt()


def signed(state, target):
    return state[-2] - R(target) * state[-1]


def sign_at(rows, z, target, q):
    value = signed(horner(rows, R(z)), target)
    margin = R((1 + abs(target)) * radius(q, len(rows)))
    if value < -margin:
        return -1
    if value > margin:
        return 1
    return 0


def check(data, rows, target, tol, l, r):
    q = max(abs(l), abs(r))
    require(l < r and q < 1, "bracket")
    N = len(rows)
    err = radius(q, N)
    before = signed(horner(rows, R(l)), target) + R((1 + abs(target)) * err)
    after = signed(horner(rows, R(r)), target) - R((1 + abs(target)) * err)
    require(before < 0 and after > 0, "failed strict time tests")
    D = err + 3 * (r - l) / (1 - q) ** 2
    mid = horner(rows, R((l + r) / 2))
    h = mid[-1]
    if D >= 1 or not R(2 * D) < h or not R(32 * D) < R(tol / 2) * h**3:
        return None
    q0 = coordinates(data, mid)
    require(all(x.rad() < R(tol / 8) for v in q0 for x in v), "roundoff budget")
    return q0, D, before, after


def locate(data, rows, target, tol):
    # An intentionally bounded numerical run. Two interior probes avoid
    # equality tests when a candidate is exactly on the target.
    l, r = -Q(1, 64), Q(1, 64)
    probes = 0
    for step in range(180):
        accepted = check(data, rows, target, tol, l, r)
        if accepted is not None:
            return accepted, l, r, probes
        for mid in ((l + r) / 2, (2 * l + r) / 3):
            sig = sign_at(rows, mid, target, max(abs(l), abs(r)))
            probes += 1
            if sig:
                if sig < 0:
                    l = mid
                else:
                    r = mid
                break
        else:
            raise ArithmeticError("increase precision or series order")
    raise ArithmeticError("bracket budget exhausted")


def run(ex):
    # Center a second expansion at an ordinary state enclosed at -c.
    # The same coefficient rule works there. Opposite auxiliary times
    # cancel, so the new parameter c gives the reference contact.
    origin = tuple(R(x) for x in ex.initial)
    c = Q(1, 257) if ex.contact is not None else Q(0)
    if c:
        seed = jets(ex.system, origin, TERMS)
        error = R(0, R(radius(c, TERMS)))
        origin = tuple(x + error for x in horner(seed, -R(c)))
    xyz = coordinates(ex.system, origin)
    require(all(distance(xyz, i) > 0 for i in range(3)), "initial contact")
    start = origin[-2] / origin[-1]
    rows = jets(ex.system, origin, TERMS)
    if c:
        require(start < 0, "non-ordinary time origin")
    targets = (
        [Q(-1, 10**35), Q(0), Q(1, 10**35)]
        if c
        else [Q(-1, 10**11), Q(0), Q(1, 10**11)]
    )
    tol = Q(1, 10**27) if c else Q(1, 10**17)
    out = {
        "case": ex.label,
        "initial_physical_time": start.str(24),
        "pair_separations_at_start": [distance(xyz, i).str(24) for i in range(3)],
        "max_position_error_requested": str(tol),
        "queries": [],
    }
    for target in targets:
        (q0, D, before, after), l, r, probes = locate(ex.system, rows, target, tol)
        row = {
            "target": str(target),
            "left": str(l),
            "right": str(r),
            "interior_probes": probes,
            "clock_residual_decisive_bounds": [before.str(18), after.str(18)],
            "state_radius": R(D).str(15),
            "positions_with_error": [
                [(x + R(0, R(tol / 2))).str(35) for x in p] for p in q0
            ],
        }
        if c:
            # Only the retrospective check knows the ground-truth contact.
            require(
                (l < c < r) if target == 0 else (r < c if target < 0 else l > c),
                "contact bracket",
            )
            if target == 0:
                # Compare the returned positions with exact contact positions.
                direct = coordinates(ex.system, tuple(R(x) for x in ex.initial))
                require(
                    all(
                        dot(sub(p, s), sub(p, s)) < R((tol / 2) ** 2)
                        for p, s in zip(q0, direct, strict=True)
                    ),
                    "contact position",
                )
                row["contains_known_contact"] = True
            else:
                gap = distance(q0, ex.contact)
                require(gap > R(tol), "ordinary query needs more precision")
                row["pair_gap_with_error"] = (gap + R(0, R(tol))).str(20)
        out["queries"].append(row)
        print(
            ex.label,
            str(target),
            probes,
            row.get("pair_gap_with_error", ""),
            flush=True,
        )
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path, help="write the brackets and enclosures as JSON"
    )
    args = parser.parse_args()
    ctx.prec = PRECISION
    report = {
        "terms": TERMS,
        "precision_bits": PRECISION,
        "examples": [run(ex) for ex in examples()],
    }
    if args.output is not None:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print("All finite position certificates passed.")


if __name__ == "__main__":
    main()

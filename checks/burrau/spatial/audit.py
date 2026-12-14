"""Independent residual and frame audit for run.py.

Requires python-flint, used only in this audit. Check the actual finite
polynomials with full products, and the re-enclosures by rational inverse.
The nominal step proposals come from the program under test.
"""

import argparse
import importlib.util
import json
import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from time import process_time

from flint import fmpz_mat as Mat
from flint import fmpz_poly as P

spec = importlib.util.spec_from_file_location(
    "spatial_run", Path(__file__).with_name("run.py")
)
orig = b = orbit = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = orig
spec.loader.exec_module(orig)


def demand(ok, message):
    if not ok:
        raise ArithmeticError(message)


def mag(p):
    return int(sum(map(abs, p.coeffs())))


def integral(p):
    # Upper bound in raw units for integral of |p| from zero to one.
    return sum((abs(int(a)) + j) // (j + 1) for j, a in enumerate(p.coeffs()))


def dd(p):
    return p.derivative().derivative()


def capture(log, name):
    fn = getattr(b, name)

    def call(*args):
        out = fn(*args)
        log.setdefault(name, []).append((args, out))
        return out

    setattr(b, name, call)


def orient():
    # Accelerations from physical pair labels; then form B-A and C-A.
    mass = [3, 4, 5]
    signs = [[0] * 3 for _ in range(3)]
    edges = [(0, 1), (0, 2), (1, 2)]
    for col, (i, j) in enumerate(edges):
        signs[i][col] = mass[j]
        signs[j][col] = -mass[i]
    weights = [[a - b for a, b in zip(signs[i], signs[0])] for i in (1, 2)]
    coeffs = [[int(j == p) - int(i == p) for p in (1, 2)] for i, j in edges]
    return weights, coeffs


def full_edges(log, H, S):
    (p, edges) = log["polynomial"][0][1]
    demand(len(p) == 6 and all(len(x) == b.N + 2 for x in p), "length")
    a, c, u, v, x, y = map(P, p)
    demand(x == u - a and y == v - c, "closure")
    J = []
    ext = []
    for k, (X, Y) in enumerate(((a, c), (u, v), (x, y))):
        _, w = edges[k][2:]
        lo, _, ew, _ = log["edge_bounds"][k][1]
        (parts, ej) = log["edge_jacobian"][k][1]
        D = X * X + Y * Y
        W = P(w)
        D0 = int(D[0])
        Dlo = 2 * D0 - mag(D)
        Dhi = mag(D)
        demand(Dlo >= lo * lo > 0, "squared norm lower bound")
        demand(
            0 <= w[0] and w[0] ** 2 * D0**3 <= S**8 < (w[0] + 1) ** 2 * D0**3, "root"
        )
        R = 2 * D * W.derivative() + 3 * D.derivative() * W
        demand(
            2 * lo**3 * ew >= (isqrt(Dhi) + 1) * (2 * D0 + integral(R)),
            "inverse-cube defect",
        )
        row = [[P(parts[0]), P(parts[1])], [P(parts[1]), P(parts[2])]]
        for i, ui in enumerate((X, Y)):
            for j, uj in enumerate((X, Y)):
                B = (D if i == j else P([])) - 3 * ui * uj
                defect = D * row[i][j] * S**2 - B * W * H**2
                demand(
                    ej * Dlo * S**2 >= integral(defect) + H**2 * mag(B) * ew,
                    "tidal defect",
                )
        J.append(row)
        ext.append((X, Y, W, ew, ej))
    return list(map(P, p[:4])), ext, J


def physical(log, H, S, q, v, next_q, next_v):
    w, coef = orient()
    x, edges, blocks = full_edges(log, H, S)
    J, err = log["jacobian"][0][1]
    full = [[P([m[i][j] for m in J]) for j in range(4)] for i in range(4)]
    base = 1 + b.N * (b.N + 3) // 2 + 17 * max(t[1][-1] for t in log["edge_bounds"])
    for i, p in enumerate(x):
        demand(p[0] == q[i] and abs(p[1] * S - H * v[i]) < S, "initial")
        demand(
            p(1) == next_q[i] and abs(p.derivative()(1) * S - H * next_v[i]) < H,
            "end reset",
        )
        rhs = sum(w[i // 2][j] * edge[i % 2] * edge[2] for j, edge in enumerate(edges))
        defect = dd(p) * S**3 - rhs * H**2
        force = sum(
            abs(w[i // 2][j]) * mag(edge[i % 2]) * edge[3]
            for j, edge in enumerate(edges)
        )
        demand(integral(defect) + H**2 * force <= (base - 1) * S**3, "nominal defect")
        for j in range(4):
            exact = sum(
                w[i // 2][k] * coef[k][j // 2] * m[i % 2][j % 2]
                for k, m in enumerate(blocks)
            )
            demand(full[i][j] == exact, "Jacobian sign")
        demand(
            sum(
                abs(w[i // 2][k] * s) * edges[k][4]
                for k, row in enumerate(coef)
                for s in row
            )
            * 2
            <= err,
            "derivative norm",
        )
    return full, err, base


S = orbit.S
M = orbit.M


def ceil(a, n):
    demand(n > 0 and a >= 0, "rounding")
    return (a + n - 1) // n


def scalar(a, b):
    demand(len(a) == len(b), "unequal")
    return sum(x * y for x, y in zip(a, b))


def tangent_group(J, err, frame, prev, H, columns, loss, edges):
    # Rebuild all variational polynomials from the logged derivative.
    n = len(frame) // 2
    demand(n in (2, 4) and len(columns) == 2 * n and len(J) == n, "dimension")
    A = Mat(frame).transpose()
    first = Mat(n, 2 * n, [A[i, j] for i in range(n) for j in range(2 * n)])
    second = Mat(
        n, 2 * n, [H * A[i + n, j] // prev for i in range(n) for j in range(2 * n)]
    )
    Z = [first, second]
    powers = [Mat(n, n, [p[k] for rows in J for p in rows]) for k in range(M)]
    for k in range(M):
        row = sum((powers[j] * Z[k - j] for j in range(k + 1)), Mat(n, 2 * n))
        Z.append(Mat(n, 2 * n, [x // (S * (k + 1) * (k + 2)) for x in row.entries()]))
    X = [[P([p[i, j] for p in Z]) for j in range(2 * n)] for i in range(n)]
    for j in range(2 * n):
        gain = max(mag(row[j]) for row in X)
        for i, row in enumerate(X):
            p = row[j]
            demand(
                p[0] == A[i, j] and abs(p[1] * prev - H * A[i + n, j]) < prev, "origin"
            )
            demand(
                p(1) == columns[j][i] and 8 * p.derivative()(1) == columns[j][i + n],
                "endpoint",
            )
            defect = S * dd(p) - sum(u * z[j] for u, z in zip(J[i], X))
            demand(
                integral(defect) + err * gain <= (loss[j] - 1) * S, "column residual"
            )
        for i in range(3 * n // 2):
            poly = X[i][j] if i < n else X[i - n // 2][j] - X[i - n][j]
            demand(mag(poly) <= edges[i][j], "edge displacement")


def normal(log, H):
    # Third (vertical) entry of the force derivative in a planar predictor.
    # Check in the physical pair convention, without using the short-tail sum.
    w, orientations = orient()
    J, err = log["normal"]
    diag = [
        P([(H * H * t) // (S * S) for t in row[3][:M]])
        for row in log["polynomial"][0][1][1]
    ]
    defects = []
    for d, (edge, cert) in zip(diag, log["edge_bounds"]):
        defect = d * (S * S) - P(edge[3]) * (H * H)
        defects.append(integral(defect) + H * H * cert[2])
    A = [[P([m[i][j] for m in J]) for j in range(2)] for i in range(2)]
    for i, row in enumerate(A):
        tot = 0
        for j, z in enumerate(row):
            coeff = [a * b[j] for a, b in zip(w[i], orientations)]
            demand(z == scalar(coeff, diag), "vertical sign")
            tot += scalar(list(map(abs, coeff)), defects)
        demand(tot <= err * S * S, "vertical defect")
    return A, err


def image(matrix, rad):
    return [ceil(scalar([abs(z) for z in row], rad), S) for row in zip(*matrix)]


def tangent(J, err, frame, prev, H, columns, loss, edges):
    groups = frame if isinstance(frame, tuple) else [frame]
    n = len(groups[0])
    demand(len(groups) * n == len(columns) == len(loss), "columns")
    for i, f in enumerate(groups):
        sl = slice(n * i, n * (i + 1))
        tangent_group(J, err, f, prev, H, columns[sl], loss[sl], [e[sl] for e in edges])


def flatten(Q):
    return Q[0] + Q[1] if isinstance(Q, tuple) else Q


def direct(frame, cols, old, new, ep, ev, clock=None, flow=None):
    """Solve the enclosure exactly in the output basis.
    Move the retained signed image to the left before bounding the error."""
    split = isinstance(frame, tuple)
    base = frame[1] if split else frame
    n, m = len(base), len(cols)
    demand(m == len(new) == len(old) and m in (n, 2 * n), "frame size")
    inverse = Mat(base).transpose().inv()
    B = Mat(cols).transpose() * S
    if clock is not None:
        B += Mat(n, 1, flow) * Mat(1, m, clock)
    if split:
        demand(old[:n] == new[:n] and len(frame[0]) == n, "fixed error symbols")
        B -= Mat(frame[0] + [[0] * n for _ in range(n)]).transpose() * S
    proj = inverse * B
    for i in range(n):
        bound = sum(abs(proj[i, j]) * old[j] for j in range(m))
        bound += sum(
            abs(inverse[i, j]) * S * S * (ep if 2 * j < n else ev) for j in range(n)
        )
        demand(bound <= new[m - n + i] * S, "full rational frame containment")


def flow_test(q, v, H, flow, last, ferr):
    for i in range(4):
        demand(abs(S * flow[i] - H * v[i]) < S, "nominal speed")
    # Direct rational range for each normalised field entry at the endpoint.
    w, _ = orient()
    near = [q[:2], q[2:], [q[2] - q[0], q[3] - q[1]]]
    for r, p in zip(last, near):
        demand(0 < r * r <= scalar(p, p) < (r + 1) ** 2, "norm at endpoint")
    for i in range(4):
        buckets = [
            (
                F(8 * a * H * H * S * row[i % 2], r**3),
                F(8 * a * H * H * S * row[i % 2], (r + 1) ** 3),
            )
            for a, row, r in zip(w[i // 2], near, last)
        ]
        demand(
            flow[4 + i] - ferr <= sum(min(pair) for pair in buckets)
            and sum(max(pair) for pair in buckets) <= flow[4 + i] + ferr,
            "flow error",
        )


def inspect(shift, log, active, old, now, stats):
    q, v, Q, R, prev = active
    xy, z, spent = old
    mx, mz, newspent = now
    H = shift.H
    a, c = shift.plane, shift.vert
    nextq, nextv = log["endpoint"]
    J, err, base = physical(log, H, S, q, v, nextq, nextv)
    demand(
        base == shift.base and shift.gaps == [o[0] for _, o in log["edge_bounds"]],
        "base",
    )
    tangent(J, err, Q, prev, H, shift.raw, a.loss, a.bound)
    J0, err0 = normal(log, H)
    tangent(J0, err0, R, prev, H, shift.zraw, c.loss, c.bound)
    flow_test(nextq, nextv, H, shift.flow, shift.last, shift.force_error)
    # The pointwise Lipschitz estimate is 2*sqrt(3)*22. The 12D
    # remainder is estimated separately for each of the three edges.
    g = min(shift.safe)
    demand(
        2500 * g >= S and 80**2 > 4 * 3 * 22**2 and g**3 > 80 * H * H * S,
        "continuous clearance",
    )
    reach, rad, nl, ell, rd, rv, shiftmax = stats
    weights, _ = orient()
    lengths = []
    for i in range(3):
        comp = [scalar(row, xy) for row in a.bound[2 * i : 2 * i + 2]] + [
            scalar(c.bound[i], z)
        ]
        sq = scalar(comp, comp)
        demand(
            shift.gaps[i] - shift.safe[i] > 4 * rad
            and ((shift.gaps[i] - shift.safe[i] - 4 * rad) * S) ** 2 > sq,
            "actual tube",
        )
        lengths.append(F(3 * sq * H * H, shift.safe[i] ** 4 * S))
    nonlin = max(scalar([abs(b) for b in row], lengths) for row in weights)
    loss = F(max(scalar(a.loss, xy), scalar(c.loss, z)), S)
    demand(
        nl >= nonlin
        and ell >= loss
        and rad > base + loss + nonlin + F(80 * H * H * S * rad, g**3),
        "residual inequality",
    )
    # At the right of the polynomial the absolute velocity error in units
    # of (8h) * S also includes the floor in returning to the physical rate.
    ev = 8 * rad + ceil(8 * H, S)
    b, w = image(shift.raw, xy), image(shift.zraw, z)
    eq0 = max(b[:4] + w[:2]) + rad
    ev0 = max(b[4:] + w[2:]) + ev
    ck = scalar(list(map(abs, shift.clock)), xy)
    demand(
        ck <= shiftmax * S
        and 4 * shiftmax <= S
        and (newspent - spent) * S * S >= H * ck,
        "absolute time",
    )
    d = F(ck, S * S)
    # Let d be the maximum shift in units of this step width.
    # Bound the trajectory both along and opposite physical time.
    speed = 1 + F(ev0, 8) + d * F(17 * H * H * S, g * g)
    demand(
        reach >= eq0 + d * (max(map(abs, shift.flow[:4])) + speed)
        and all(u - b > 4 * reach for u, b in zip(shift.last, shift.safe)),
        "shift stays regular",
    )
    demand(
        rd >= d * speed
        and rv >= d * (shift.force_error + F(8 * 80 * H * H * S * reach, g**3)),
        "remainder for time correction",
    )
    direct(a.frame, shift.raw, xy, mx, rad + rd, ev + rv, shift.clock, shift.flow)
    direct(c.frame, shift.zraw, z, mz, rad + rd, ev + rv)
    return nextq, nextv, a.frame, c.frame, 8 * H


def run(plain, steps, report):
    bits = 68 if plain else 55
    log = {}
    for name in ("polynomial", "edge_bounds", "edge_jacobian", "jacobian"):
        capture(log, name)
    normal0, field0, original = orig.vertical, orig.planar_field, orig.Shift.apply
    n = t = 0
    start = process_time()
    q = [-3 * S, -4 * S, 0, -4 * S]
    prev = 8 * orig.choose(q)
    e = 2 * (S >> bits)
    ev = ceil(prev * e, S)

    def frame(d):
        def diag(k):
            return [
                [int(i == j) * (S if i * 2 < d else k) for j in range(d)]
                for i in range(d)
            ]

        return diag(S) if plain else (diag(prev), diag(S))

    active = q, [0] * 4, frame(8), frame(4), prev
    box = (
        ([e] * 4 + [ev] * 4, [e] * 2 + [ev] * 2, 0)
        if plain
        else ([e] * 8 + [0] * 8, [e] * 4 + [0] * 4, 0)
    )
    worst = S
    maxchange = 0

    def capture_normal(*args):
        r = normal0(*args)
        log["normal"] = r
        return r

    def capture_field(q, v, H):
        log["endpoint"] = q, v
        return field0(q, v, H)

    def audit(shift, *old):
        nonlocal n, t, active, box, worst, maxchange
        demand(old == box, "contiguous frame")
        res, stats = original(shift, *old)
        active = inspect(shift, log, active, old, res, stats)
        box = res
        worst = min(worst, min(shift.safe))
        maxchange = max(maxchange, stats[6])
        log.clear()
        t += shift.H
        n += 1
        if report and n % report == 0:
            print("audited", n, t / S, round(process_time() - start, 3), flush=True)
        if n == steps:
            raise StopIteration
        return res, stats

    orbit.vertical, orbit.planar_field, orbit.Shift.apply = (
        capture_normal,
        capture_field,
        audit,
    )
    try:
        answer = orbit.certify(bits, plain)
    except StopIteration:
        print("PARTIAL", n)
        return

    q, v, Q, R, prev = active
    xy, z, spent = box
    veq, vez = image(flatten(Q), xy), image(flatten(R), z)
    eq = max(veq[:4] + vez[:2])
    ev = ceil(max(veq[4:] + vez[2:]) * S, prev)
    demand(t - spent > 0 and 5 * (t + spent) <= 303 * S, "terminal time")
    summary = {
        "count": n,
        "scale": S,
        "k": bits,
        "projection": 256,
        "t": t,
        "spent": spent,
        "eq": eq,
        "ev": ev,
        "q": q,
        "v": v,
        "min_gap": worst,
        "max_phase": maxchange,
    }
    demand(all(answer[k] == v for k, v in summary.items()), "final envelope")
    expected = json.loads(Path(__file__).with_name(f"phase{bits}.json").read_text())
    demand(expected == json.loads(json.dumps(answer)), "stored result")
    verify_snapshot(summary)
    print(
        "PASS",
        bits,
        "steps",
        n,
        "frames",
        2 * n,
        "columns",
        (12 if plain else 24) * n,
        "elapsed CPU",
        round(process_time() - start, 3),
    )


def verify_snapshot(d):
    """Compare exact relative-coordinate boxes with all 11 Lean snapshot bounds."""
    q, v, eq, ev, S = d["q"], d["v"], d["eq"], d["ev"], d["scale"]

    def window(a, w, scale, lo, hi):
        if lo is not None:
            demand(scale * (a - w) >= lo * S, "lower")
        if hi is not None:
            demand(scale * (a + w) <= hi * S, "upper")

    for i in range(2):
        window(q[2 + i] - q[i], 2 * eq, 10000, (-3359, 1599)[i], (-3356, 1602)[i])
        window(
            -4 * q[i] - 5 * q[2 + i],
            9 * eq,
            1000,
            (1629, 4448)[i] * 9,
            (1630, 4449)[i] * 9,
        )
        window(v[2 + i] - v[i], 2 * ev, 1000, (5441, -1583)[i], None)
        window(-4 * v[i] - 5 * v[2 + i], 9 * ev, 1000, (1006, 2954)[i] * 9, None)
    demand(20000 * eq <= S and 1000 * ev <= S, "vertical bounds")
    demand(
        d["min_gap"] * 2500 >= S
        and 0 <= d["spent"] < d["t"]
        and 5 * (d["t"] + d["spent"]) <= 303 * S,
        "global margins",
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--plain", action="store_true")
    p.add_argument("--steps", type=int, default=0)
    p.add_argument("--report", type=int, default=500)
    run(**vars(p.parse_args()))

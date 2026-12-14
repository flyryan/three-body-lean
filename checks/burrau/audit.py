"""Independent check of the short integer calculation.

Use Python 3.12 and python-flint. Form the *entire*
polynomial defects, including the coefficients discarded by the short
verifier. Use an exact matrix inverse instead of its norm estimate.
"""

import argparse
import json
from math import isqrt
from time import process_time

import run as b
from flint import fmpz_mat as Matrix
from flint import fmpz_poly as P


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
        _d, w = edges[k][2:]
        lo, _, ew, _ef = log["edge_bounds"][k][1]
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


def variational(log, H, S, Q, prev, J, err):
    cols, bound, loss = log["tangent"][0][1]
    # New construction via matrix multiplications at every coefficient.
    A = Matrix(Q).transpose()
    a = [[int(A[i, j]) for j in range(8)] for i in range(4)]
    c = [[int(A[i + 4, j]) * H // prev for j in range(8)] for i in range(4)]
    Z = [Matrix(a), Matrix(c)]
    mats = [Matrix([[f[n] for f in row] for row in J]) for n in range(b.M)]
    for n in range(b.M):
        total = sum((mats[j] * Z[n - j] for j in range(n + 1)), Matrix(4, 8))
        den = S * (n + 1) * (n + 2)
        Z.append(Matrix(4, 8, [int(v) // den for v in total.entries()]))
    polys = [[P([m[i, j] for m in Z]) for j in range(8)] for i in range(4)]
    for j in range(8):
        gain = max(mag(row[j]) for row in polys)
        demand(gain <= bound, "tangent displacement")
        for i, row in enumerate(polys):
            p = row[j]
            demand(
                p(1) == cols[j][i] and 8 * p.derivative()(1) == cols[j][i + 4],
                "tangent image",
            )
            demand(
                p[0] == Q[j][i] and abs(p[1] * prev - H * Q[j][i + 4]) < prev,
                "tangent start",
            )
            R = S * dd(p) - sum(u * v[j] for u, v in zip(J[i], polys))
            demand(integral(R) + err * gain <= (loss - 1) * S, "tangent defect")
    return bound, loss, cols


def audit(log, q, v, Q, r, prev, H, out):
    S = b.S
    nq, nv, nQ, nr, nprev, gap = out
    exact_J, err, base = physical(log, H, S, q, v, nq, nv)
    bound, loss, cols = variational(log, H, S, Q, prev, exact_J, err)
    (_, _, eq, ev), _ = log["rebox"][0]
    d = (sum(r) * bound + S - 1) // S
    low = min(c[1][0] for c in log["edge_bounds"])
    demand(132 * H**2 * S <= gap**3 and gap > 0, "contraction")
    demand((low - gap) > 3 * (d + eq), "continuous gap")
    demand(
        (eq * S - 2 * base * S - 2 * loss * sum(r)) * gap**4
        >= 1600 * H**2 * d**2 * S**2,
        "nonlinear budget",
    )
    demand((ev - 8 * eq) * S >= 8 * H and nprev == 8 * H, "velocity reset")
    U = Matrix(nQ).transpose()
    T = U.inv()
    A = T * Matrix(cols).transpose()
    for i in range(8):
        rad = sum(
            abs(A[i, j]) * r[j] + abs(T[i, j]) * S * (eq if j < 4 else ev)
            for j in range(8)
        )
        demand(rad <= nr[i], "exact frame radius")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--every", type=int, default=1)
    p.add_argument("--max-steps", type=int, default=10000)
    p.add_argument("--save")
    args = p.parse_args()
    S = b.S
    q = [-3 * S, -4 * S, 0, -4 * S]
    v = [0] * 4
    Q = [[S if i == j else 0 for i in range(8)] for j in range(8)]
    radii = [0] * 8
    prev = 8 * b.choose(q)
    log = {}
    for fn in (
        "polynomial",
        "edge_bounds",
        "edge_jacobian",
        "jacobian",
        "tangent",
        "rebox",
    ):
        capture(log, fn)
    floor = S
    checked = n = t = 0
    tic = process_time()
    while t < 72 * S and n < args.max_steps:
        log.clear()
        H = min(b.choose(q), 72 * S - t)
        state = q, v, Q, radii, prev, H
        out = b.step(*state)
        if n % args.every == 0 or out[-1] * 1000 < S or t + H == 72 * S:
            audit(log, *state, out)
            checked += 1
        q, v, Q, radii, prev, g = out
        n += 1
        t += H
        floor = min(g, floor)
        if n == 1 or n % 100 == 0 or t == 72 * S:
            print(
                "audit",
                n,
                "time",
                t / S,
                "checked",
                checked,
                "cpu",
                round(process_time() - tic, 2),
                flush=True,
            )
    if t == 72 * S:
        eq, ev = b.endpoint(q, v, Q, radii, prev)
        demand(2500 * floor >= S, "global clearance")
        if args.save:
            with open(args.save, "w") as f:
                json.dump(
                    {
                        "n": n,
                        "checked": checked,
                        "t": t,
                        "S": S,
                        "q": q,
                        "v": v,
                        "eq": eq,
                        "ev": ev,
                        "floor": floor,
                    },
                    f,
                )
        print(
            "PASS", checked, n, "at", t // S, "worst gap >=", floor, "/", S, flush=True
        )
    else:
        print("partial audit", checked, n, flush=True)


if __name__ == "__main__":
    main()

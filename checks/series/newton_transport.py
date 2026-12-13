"""Generate a deterministic signed variation proposal on the Seven example.

This file is outside the proof. All divisions, truncated powers and heuristic
step choices here are proposals which the validator must independently check.
No alignment of the initial errors or of the per-step residuals is assumed.
"""

import argparse
from fractions import Fraction as F
from math import ceil as roundup
from math import isqrt, log2, sqrt
from pathlib import Path
from time import monotonic

from flint import fmpz_mat as Mat
from flint import fmpz_poly as Poly
from newton_fast import Jets
from newton_propose import PAIRS, cost, dot, low
from newton_reprice import cap, ceil, charge, norm
from newton_tight import barriers, compare
from newton_witness import distances, seven

MASSES = (3, 4, 5)


def vectors(p):
    return [[p[3 * b + i] - p[3 * a + i] for i in range(3)] for _, a, b in PAIRS]


def quotient(u, z, n):
    """First n coefficients of u/z with integer flooring."""
    t = []
    d = int(z[0])
    if d <= 0:
        raise ArithmeticError("invalid constant coefficient")
    for j in range(n):
        t.append((int(u[j]) - sum(t[l] * int(z[j - l]) for l in range(j))) // d)
    return Poly(t)


def variational(S, h, p, w, n):
    """Position jets for each of 21 independent unit impulses."""
    A = [Mat(9, 9) for j in range(n)]
    B = [Mat(9, 21) for j in range(n)]
    grad = []
    for (_, a, b), U, W in zip(PAIRS, vectors(p), w):
        z = dot(U, U)
        G = [quotient(-3 * S * W * u, z, n + 1) for u in U]
        grad.append(G)
        for i in range(3):
            base = W * U[i]
            for j in range(n):
                y = int(base[j])
                B[j][3 * a + i, 18 + b] += y
                B[j][3 * b + i, 18 + a] -= y
            for k in range(3):
                jmat = U[i] * G[k] + (S * W if i == k else 0)
                for j in range(n):
                    y = int(jmat[j]) // S
                    for l, r in ((a, b), (b, a)):
                        A[j][3 * l + i, 3 * r + k] += y * MASSES[r]
                        A[j][3 * l + i, 3 * l + k] -= y * MASSES[r]
    H = h.numerator
    D = h.denominator
    if S % D:
        raise ArithmeticError("incompatible phase scale")
    columns = [Mat(9, 21), Mat(9, 21)]
    for i in range(9):
        columns[0][i, i] = S
        columns[1][i, 9 + i] = S * H // D
    for j in range(n - 1):
        total = B[j]
        for k in range(j + 1):
            total += A[k] * columns[j - k]
        den = S * D * D * (j + 1) * (j + 2)
        columns.append(Mat(9, 21, [int(x) * H * H // den for x in total.entries()]))
    for k in range(21):
        q = [Poly([x[j, k] for x in columns]) for j in range(9)]
        r = [
            Poly([int(z[l]) // S for l in range(n + 1)])
            for z in [dot(u, v) for u, v in zip(vectors(q), grad)]
        ]
        yield q, r


def price(S, h, p, w, d, qs):
    h2 = h * h
    U = vectors(p)
    Z = [dot(u, u) for u in U]
    bill = max(cap(S, z, u) for z, u in zip(Z, w))
    pole = F(bill, S**6 * d**2)
    D = h.denominator**2
    N = h.numerator**2
    edge = F(d, S)
    for k, (q, r) in enumerate(qs):
        res = [z.derivative().derivative() * (S * D) for z in q]
        E = 0
        for (_, a, b), u, y, z, t, g in zip(PAIRS, U, w, Z, r, vectors(q)):
            E = max(E, cost(z * t + 3 * y * dot(u, g)))
            for i in range(3):
                hz = N * (y * g[i] + t * u[i])
                res[3 * a + i] -= hz * MASSES[b]
                res[3 * b + i] += hz * MASSES[a]
                if k == 18 + b:
                    res[3 * a + i] -= N * y * u[i]
                if k == 18 + a:
                    res[3 * b + i] += N * y * u[i]
        C = F(norm(list(map(cost, res))), S * S * D)
        # 2 for the differential and 2 for pair gaps.
        R = F(norm(list(map(cost, q))), S)
        yield C + h2 * (12 * (4 * R * pole + F(E, S**3)) / edge + 2 * pole)


def transition(S, h, qs):
    H = h.numerator
    D = h.denominator
    cols = Mat(21, 21)
    for k, (q, r) in enumerate(qs):
        for j, v in enumerate(q):
            cols[j, k] = v(1) * H
            cols[j + 9, k] = v.derivative()(1) * D
        if k >= 18:
            cols[k, k] = S * H
    return cols, S * H


def start(S, base):
    return Mat(
        21,
        21,
        [
            ceil(21 * (S * x) ** 2) if i == j else 0
            for i, x in enumerate(base)
            for j in range(21)
        ],
    )


def sizes(K, S, m, G):
    group = [sum(int(G[3 * i + j, 3 * i + j]) for j in range(3)) for i in range(6)]
    return [F(1 + isqrt((K + m) * max(group[j : j + 3]) // K), S) for j in (0, 3)]


def advance(K, S, G, A, d, t, u):
    X = A * G * A.transpose()
    sq = d * d
    z = [21 + ceil(21 * K * (S * x) ** 2) for x in (t, u, F(0))]
    return Mat(
        21,
        21,
        [
            int(x) // sq + (z[i // 189] if i % 22 == 0 else 0)
            for i, x in enumerate(X.entries())
        ],
    )


def coefficients(S, H, p, w, q, v, qball, vball, delta, n):
    roots = [isqrt(low(dot(u, u))) for u in vectors(p)]
    d = min(roots) * 1023 // 1024
    residual, L, slack = charge(S, H, p, w, d)
    if min(roots) != isqrt(slack):
        raise ArithmeticError("inconsistent squared distance")
    a = norm([S * x - int(z[0]) for x, z in zip(q, p)]) + 1
    b = H * norm([S * x - int(z[1]) / H for x, z in zip(v, p)])
    mass = 2 * H**2 * F(S**2, d**2)
    rho, sig, _ = compare(
        S, H, d, roots, a + S * qball, b + S * H * vball, residual + S * delta * mass
    )
    qs = list(variational(S, H, p, w, n))
    fees = list(price(S, H, p, w, d, qs))
    jac = sum(
        fee * scale for fee, scale in zip(fees, [qball] * 9 + [vball] * 9 + [delta] * 3)
    )
    gap = F(d, S)
    qsup = F(rho, S)
    nonlinear = H**2 * (12 * 12 * qsup**2 / gap**4 + 8 * delta * qsup / gap**3)
    X, Y = barriers(a, b, residual + S * (nonlinear + jac), L)
    return d, rho, sig, F(ceil(X), S), F(ceil(Y / H), S), qs, fees, nonlinear, jac


def run(
    out, stop, bits, cube, degree, weight, safety, quiet, clockbits, shifts, progress
):
    if min(stop, degree, weight, bits, cube, clockbits, progress, safety) <= 0:
        raise ValueError("positive settings required")
    if not (
        0 < stop <= 100
        and 80 <= bits <= 1024
        and 0 <= cube <= bits
        and 6 <= degree <= 150
        and weight >= 1
        and 0.0 < safety <= 0.35
        and 0 <= quiet <= 60
        and 16 <= clockbits <= 31
    ):
        raise ValueError("parameters outside proposal range")
    m, g, q, v = seven()
    eps = F(1, 2**cube) if cube else F(0)
    delta = 7 * eps
    K = weight
    S = 1 << bits
    U = 1 << (shifts or bits)
    G = start(U, [2 * eps] * 18 + [delta] * 3)
    jets = Jets(quiet)
    now = monotonic()
    clock = 1 << clockbits
    t = F(0)
    i = 0
    maxq = maxv = F(0)
    zeros = 0
    try:
        with (
            Path(out + ".wtn").open("w") as f,
            Path(out + ".var").open("w") as f2,
            Path(out + ".steps").open("w") as log,
        ):
            while t < stop:
                qball, vball = sizes(K, U, i, G)
                Q = [round(x * S) for x in q]
                V = [round(x * S) for x in v]
                a = min(distances(Q, S))
                jets.quiet = max(quiet, quiet + roundup(-5 * log2(a)))
                H = min(
                    F(max(1, int(clock * safety * sqrt(a**3 / 12))), clock), stop - t
                )
                p, w = jets(m, g, Q, V, H, roundup(bits * 0.78) + 8, S)
                try:
                    d, rho, sig, tau, ups, qs, fees, nonlinear, jac = coefficients(
                        S, H, p, w, q, v, qball, vball, delta, degree
                    )
                except ArithmeticError as exc:
                    raise ArithmeticError(
                        f"at {i}, t={float(t)} qball={float(qball)} vball={float(vball)}"
                    ) from exc
                mat, den = transition(S, H, qs)
                G = advance(K, U, G, mat, den, tau, ups)
                maxq = max(maxq, F(rho, S))
                maxv = max(maxv, F(sig, S))
                f.write(f"{bits} {H} {d} {rho} {sig}\n")
                f.writelines(" ".join(map(str, z.coeffs())) + "\n" for z in p + w)
                for phi, pole in qs:
                    for z in phi + pole:
                        if not z:
                            zeros += 1
                        f2.write((" ".join(map(str, z.coeffs())) or "0") + "\n")
                q = [F(int(z(1)), S) for z in p]
                v = [F(int(z.derivative()(1)), S * H) for z in p]
                t += H
                i += 1
                print(
                    i,
                    H,
                    qball,
                    vball,
                    tau,
                    ups,
                    int(G[0, 0]),
                    int(G[13, 14]),
                    float(max(fees)),
                    float(nonlinear),
                    float(jac),
                    file=log,
                )
                if i % progress == 0 or t == stop:
                    print(
                        i,
                        round(float(t), 6),
                        "q,v",
                        format(float(rho / S), ".3g"),
                        format(float(sig / S), ".3g"),
                        "fee",
                        format(float(max(fees)), ".2g"),
                        "quadratic",
                        format(float(nonlinear), ".2g"),
                        "linear",
                        format(float(jac), ".2g"),
                        "MB",
                        round((f.tell() + f2.tell()) / 1e6, 2),
                        "elapsed",
                        round(monotonic() - now, 3),
                        flush=True,
                    )
    finally:
        jets.close()
    print(
        "end",
        i,
        t,
        "max q,v",
        float(maxq),
        float(maxv),
        "nominal jet rows",
        jets.rows,
        "columns",
        21 * i,
        "zero polynomials",
        zeros,
        "elapsed",
        round(monotonic() - now, 2),
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", required=True)
    p.add_argument("--stop", type=F, default=F(12))
    p.add_argument("--bits", type=int, default=120)
    p.add_argument("--cube", type=int, default=52)
    p.add_argument("--degree", type=int, default=18)
    p.add_argument("--weight", type=int, default=512)
    p.add_argument("--safety", type=float, default=0.125)
    p.add_argument("--quiet", type=int, default=14)
    p.add_argument("--clockbits", type=int, default=28)
    p.add_argument("--shifts", type=int, default=0)
    p.add_argument("--progress", type=int, default=50)
    run(**vars(p.parse_args()))

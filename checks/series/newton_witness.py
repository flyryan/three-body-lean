"""Generate a polynomial witness for the Newtonian initial-value problem.

This is an untrusted proposer. It can be replaced by any other source of
polynomials. All interval tests are recomputed by the separate Lean code.
"""

import argparse
from contextlib import nullcontext
from fractions import Fraction as F
from math import isqrt, sqrt
from pathlib import Path
from time import monotonic

from flint import fmpz_poly as P

A, B, C = 0, 1, 2
I = range(3)
IX = range(9)
pairs = ((A, B), (B, C), (A, C))


def up(x):
    return -(-x.numerator // x.denominator)


def norm(poly):
    return sum(abs(int(c)) for c in poly.coeffs())


def seven():
    # Enclosures.TestFlight.problem 1. The untrusted program does not
    # provide any masses, launch parameters or target values to Lean.
    return (
        (3, 4, 5),
        1,
        [1, 3, 0, -2, -1, 0, 1, -1, 0],
        [F(1, 10**6), 0, F(1, 1000), -F(3, 4000000), 0, -F(1, 500), 0, 0, F(1, 1000)],
    )


def adjust(h, v):
    return v * h.numerator // h.denominator


def jets(m, G, q, v, H, n, D):
    """Unnormalized power series on [0,1], all coefficients dyadic."""
    p = [[q[j], adjust(H, v[j])] for j in IX]
    gap = [([], [], []) for _ in I]
    R = [[] for _ in I]
    inv = [[] for _ in I]
    h2 = H**2 * G
    for r in range(n + 1):
        acc = [0] * 9
        for i, (a, b) in enumerate(pairs):
            w = inv[i]
            z = gap[i]
            d = R[i]
            s = 0
            for j in I:
                x = z[j]
                x.append(p[3 * b + j][r] - p[3 * a + j][r])
                s += sum(u * y for u, y in zip(x, reversed(x)))
            d.append(s // D)
            if r == 0:
                w.append(isqrt(D**5 // d[0] ** 3))
            else:
                w.append(
                    -sum((2 * r + t) * d[t] * w[r - t] for t in range(1, r + 1))
                    // (2 * r * d[0])
                )
            if r <= n - 2:
                for j, x in enumerate(z):
                    f = sum(u * y for u, y in zip(x, reversed(w)))
                    acc[3 * a + j] += m[b] * f
                    acc[3 * b + j] -= m[a] * f
        if r <= n - 2:
            div = D * h2.denominator * (r + 1) * (r + 2)
            for j in IX:
                p[j].append(acc[j] * h2.numerator // div)
    return [P(z) for z in p], [P(z) for z in inv]


def distances(q, D):
    return [
        sqrt(sum(((q[3 * b + j] - q[3 * a + j]) / D) ** 2 for j in I)) for a, b in pairs
    ]


def bound(m, G, p, w, H, D):
    """Coefficient tests for acceleration discrepancy and distance."""
    d = 10**50 * D
    aw = [P([]) for _ in IX]
    cap = 0
    for j, (a, b) in enumerate(pairs):
        gap = [p[3 * b + i] - p[3 * a + i] for i in I]
        z = sum(x * x for x in gap)
        low = 2 * int(z[0]) - norm(z)
        if low <= 0 or int(w[j][0]) * 2 <= norm(w[j]):
            return
        d = min(d, isqrt(low))
        cap = max(cap, norm(z**3 * w[j] ** 2 - D**8))
        for l, x in enumerate(gap):
            f = x * w[j]
            aw[3 * a + l] += m[b] * f
            aw[3 * b + l] -= m[a] * f
    d = (d * 1023) // 1024
    if d <= 0:
        return
    a = G * H**2
    jmax = 0
    for i in I:
        e = sum(
            norm(
                p[3 * i + j].derivative().derivative() * (D * a.denominator)
                - aw[3 * i + j] * a.numerator
            )
            for j in I
        )
        jmax = max(jmax, e)
    # E,D*E. The acceleration residual includes the approximation of
    # each inverse-cube law and the polynomial identity for each body.
    E = F(jmax, D * a.denominator) + F(a * sum(m) * cap, D**5 * d**2)
    L = F(a * 4 * sum(m) * D**3, d**3)
    return d, E, L


def step(m, G, q, v, eq, ev, H, n, D, *, propose=jets):
    p, w = propose(m, G, q, v, H, n, D)
    t = bound(m, G, p, w, H, D)
    if t is None:
        return
    d, E, L = t
    if L >= F(3, 4):
        return
    # q,v denote integer views of the input centers. Account for the
    # difference between the network endpoints and these views.
    a = eq
    b = ev + max(
        sum(abs(int(p[3 * i + j][1]) / H - v[3 * i + j]) for j in I) for i in I
    )
    rho = up((a + (b + 1) * abs(H) + E + 1) / (1 - L))
    sigma = up(b + (L * rho + E) / abs(H))
    if not (a + abs(H) * sigma < rho and b + (L * rho + E) / abs(H) <= sigma):
        raise ArithmeticError("internal margin")
    if 2 * rho * 1023 > d:
        raise ArithmeticError("loss of useful accuracy at step")
    q1 = [int(x(1)) for x in p]
    v1 = [int(x.derivative()(1)) / H for x in p]
    v2 = [int(y) for y in v1]
    e = up(max(sum(abs(v1[3 * i + j] - v2[3 * i + j]) for j in I) for i in I))
    return p, w, d, rho, sigma, L, q1, v2, sigma + e


def generate(k, n, tau, output=None, stop=F(12), adaptive=False):
    if not (k > 0 and n >= 2 and 0 < tau < 1 and stop > 0):
        raise ValueError("invalid settings")
    m, G, p, V = seven()
    D = 2**k
    q = [int(x * D) for x in p]
    v = [int(x * D) for x in V]
    eq = 0
    ev = 3
    count = 0
    rejected = 0
    t = F(0)
    used = 0
    start = monotonic()
    clock = 1 << 28
    with Path(output).open("w") if output else nullcontext(None) as out:
        while t < stop:
            dist = distances(q, D)
            a = min(dist)
            j = dist.index(a)
            h = max(1, int(tau * sqrt(a**3 / (G * sum(m))) * clock))
            N = n
            if adaptive and eq:
                N = min(n, max(22, ((k - eq.bit_length() + 30) * 10 + 17) // 18))
            while True:
                H = min(F(h, clock), stop - t)
                sol = step(m, G, q, v, eq, ev, H, N, D)
                if sol is not None:
                    break
                rejected += 1
                if h <= 1:
                    raise ArithmeticError("minimum step")
                h //= 2
            p, w, d, rho, sigma, L, q, v, ev = sol
            eq = rho
            used += N + 1
            if out:
                out.write(f"{k} {H} {d} {rho} {sigma}\n")
                for z in p + w:
                    out.write(" ".join(str(int(y)) for y in z.coeffs()) + "\n")
            t += H
            count += 1
            if count % 10 == 1 or t == stop:
                print(
                    count,
                    float(t),
                    float(H),
                    j,
                    round(a, 7),
                    "lower",
                    round(d / D, 7),
                    "bits",
                    k - rho.bit_length(),
                    "L",
                    round(float(L), 3),
                    "n",
                    N,
                    "elapsed",
                    round(monotonic() - start, 3),
                    flush=True,
                )
    print(
        "complete",
        count,
        "steps",
        rejected,
        "retries",
        used,
        "nominal rows",
        k - rho.bit_length(),
        "bits",
    )
    print([z / D for z in q])
    print([z / D for z in v])


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--bits", type=int, default=432)
    a.add_argument("--degree", type=int, default=144)
    a.add_argument("--safety", type=float, default=0.125)
    a.add_argument("--stop", type=F, default=F(12))
    a.add_argument("--out")
    a.add_argument("--adaptive", action="store_true")
    opt = a.parse_args()
    generate(opt.bits, opt.degree, opt.safety, opt.out, opt.stop, opt.adaptive)

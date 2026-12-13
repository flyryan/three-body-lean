"""Recompute the error bounds for Newton.Swift.verify.

This only changes the dyadic position and velocity radii. All other header
fields, the original time grid, and all polynomial lines are preserved.
Check the resulting file with the Lean program.
"""

import argparse
from fractions import Fraction as F
from pathlib import Path
from time import monotonic

from flint import fmpz_poly as Poly
from newton_propose import PAIRS, cost, dot, low


def ceil(a):
    return -(-a.numerator // a.denominator)


def cap(S, z, w):
    # At index i, c_i corresponds to degree i+1 of X(3z'w+2zw').
    wronskian = 3 * z.derivative() * w + 2 * z * w.derivative()
    fee = sum((abs(int(v)) + i) // (i + 1) for i, v in enumerate(wronskian.coeffs()))
    return abs(int(z[0]) ** 3 * int(w[0]) ** 2 - S**8) + cost(z) ** 2 * cost(w) * fee


def norm(xs):
    return max(sum(abs(c) for c in xs[j : j + 3]) for j in (0, 3, 6))


def charge(S, h, p, w, d):
    m = (3, 4, 5)
    bill = 0
    slack = None
    residual = [z.derivative().derivative() * (S * h.denominator**2) for z in p]
    for j, (_, left, k) in enumerate(PAIRS):
        gap = [p[3 * k + i] - p[3 * left + i] for i in range(3)]
        sq = dot(gap, gap)
        if low(w[j]) <= 0:
            raise ArithmeticError("pole")
        a = low(sq)
        slack = a if slack is None else min(a, slack)
        bill = max(bill, cap(S, sq, w[j]))
        for i, g in enumerate(gap):
            term = (g * w[j]) * (h.numerator**2)
            residual[3 * left + i] -= term * m[k]
            residual[3 * k + i] += term * m[left]
    first = F(norm([cost(r) for r in residual]), S * h.denominator**2)
    second = h * h * 12 * F(bill, d * d * S**5)
    L = 48 * h * h * F(S**3, d**3)
    return first + second, L, slack


def reprice(source, out, stop):
    if Path(source).resolve() == Path(out).resolve():
        raise ValueError("distinct output path required")
    q = [1, 3, 0, -2, -1, 0, 1, -1, 0]
    v = [F(1, 10**6), 0, F(1, 1000), -F(3, 4000000), 0, -F(1, 500), 0, 0, F(1, 1000)]
    eq = ev = t = F(0)
    start = monotonic()
    worst = 0
    with Path(source).open("rb") as f, Path(out).open("wb") as g:
        for idx, line in enumerate(f):
            k, h, d, oq, ov = line.split()
            S = 1 << int(k)
            H = F(h.decode("ascii"))
            gap = int(d)
            rows = [next(f) for _ in range(12)]
            data = [Poly(list(map(int, x.split()))) for x in rows]
            p, w = data[:9], data[9:]
            E, L, slack = charge(S, H, p, w, gap)
            if not (H > 0 and gap > 0 and L < 1):
                raise ArithmeticError("infeasible")
            a = S * eq + norm([S * x - int(z[0]) for x, z in zip(q, p)])
            b = S * ev + norm([S * x - int(z[1]) / H for x, z in zip(v, p)])
            rho = ceil((a + H * (b + 1) + E + 1) / (1 - L))
            sig = ceil(b + (L * rho + E) / H)
            if not (
                (gap + 2 * rho) ** 2 <= slack
                and a + H * sig < rho
                and H * b + L * rho + E <= H * sig
            ):
                raise ArithmeticError(f"failed step {idx}")
            worst = max(worst, F(rho, int(oq)), F(sig, int(ov)))
            eq, ev = F(rho, S), F(sig, S)
            q = [F(int(z(1)), S) for z in p]
            v = [F(int(z.derivative()(1)), S * H) for z in p]
            t += H
            g.write(
                b" ".join([k, h, d, str(rho).encode("ascii"), str(sig).encode("ascii")])
                + b"\n"
            )
            g.writelines(rows)
            if idx % 50 == 49 or t == stop:
                print(
                    idx + 1,
                    float(t),
                    int(k) - rho.bit_length(),
                    "position bits, worst factor",
                    round(float(worst), 4),
                    "elapsed",
                    round(monotonic() - start, 3),
                    flush=True,
                )
    if t != stop:
        raise ValueError("wrong time")
    print("end", idx + 1, stop, float(eq), float(ev))


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("witness")
    a.add_argument("--out", required=True)
    a.add_argument("--stop", type=F, required=True)
    b = a.parse_args()
    reprice(b.witness, b.out, b.stop)

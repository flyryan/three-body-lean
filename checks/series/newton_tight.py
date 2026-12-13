"""Propose a panel file for Newton.Tight from a fixed Cartesian witness.

The time grid and every polynomial are kept byte-for-byte. Only the two
displayed error radii may change. No output is evidence of validity until
the independent Lean checker accepts these panels with the stated inputs.
"""

import argparse
from fractions import Fraction as F
from math import isqrt, log2
from pathlib import Path
from time import monotonic

from flint import fmpz_poly as Poly
from newton_propose import PAIRS, dot, low
from newton_reprice import ceil, charge, norm


def barriers(a, b, E, L):
    # All errors except L are in units of the current coefficient ulp.
    if not (0 <= L < 12 and E >= 0 and a >= 0 and b >= 0):
        raise ArithmeticError("nonpositive comparison or excessive step")
    c = E + L * a
    d = L * b
    f = L * (12 * c + 4 * d) / (12 - L)
    return a + b + c / 2 + d / 6 + f / 24, b + c + d / 2 + f / 6


def factor(S, H, gap, roots, rho):
    x, y, z = (max(gap, r - 2 * rho) for r in roots)
    return (
        4
        * (H**2)
        * S**3
        * max(F(4, x**3) + F(5, z**3), F(5, y**3) + F(3, x**3), F(3, z**3) + F(4, y**3))
    )


def upper(x, k=56):
    return F(ceil(x * (1 << k)), 1 << k)


def compare(S, H, gap, roots, a, b, E):
    # Use the global gap to get a first ceiling, then take the tighter
    # per-pair distances. L increases with the allowed position radius.
    L0 = upper(36 * H**2 * F(S**3, gap**3))
    cap = ceil(barriers(a, b, E, L0)[0])
    L = upper(factor(S, H, gap, roots, cap))
    x, y = barriers(a, b, E, L)
    rho = ceil(x)
    sigma = ceil(max(y, E + L * rho) / H)
    if not (
        0 < rho <= cap
        and gap + 2 * rho <= min(roots)
        and factor(S, H, gap, roots, rho) <= L
    ):
        raise ArithmeticError("clearance or radius inconsistency")
    return rho, sigma, L


def repriced(source, out, stop, qball=F(0), vball=F(0), delta=F(0)):
    if Path(source).resolve() == Path(out).resolve():
        raise ValueError("distinct output required")
    if min(qball, vball, delta) < 0:
        raise ValueError("negative radius")
    q = [1, 3, 0, -2, -1, 0, 1, -1, 0]
    v = [F(1, 10**6), 0, F(1, 1000), -F(3, 4000000), 0, -F(1, 500), 0, 0, F(1, 1000)]
    eq, ev, t = qball, vball, F(0)
    start = monotonic()
    # Diagnostic for propagation of a common product error and both
    # initial radii on this fixed sequence of panels. Rounding is outward.
    cq = cv = F(1)
    peakq = peakv = F(0)
    with Path(source).open("rb") as f, Path(out).open("wb") as g:
        for idx, line in enumerate(f):
            k, h, d, _oq, _ov = line.split()
            S = 1 << int(k)
            H = F(h.decode("ascii"))
            gap = int(d)
            rows = [next(f) for _ in range(12)]
            data = [Poly(list(map(int, x.split()))) for x in rows]
            p, w = data[:9], data[9:]
            E, _, slack = charge(S, H, p, w, gap)
            if not (H > 0 and gap > 0):
                raise ArithmeticError("bad input panel")
            roots = []
            for _, j, b in PAIRS:
                z = [p[3 * b + i] - p[3 * j + i] for i in range(3)]
                roots.append(isqrt(low(dot(z, z))))
            if min(roots) != isqrt(slack):
                raise ArithmeticError("inconsistent square bounds")
            a = S * eq + norm([S * x - int(z[0]) for x, z in zip(q, p)]) + 1
            b = H * (S * ev + norm([S * x - int(z[1]) / H for x, z in zip(v, p)]))
            M = 2 * H**2 * F(S**2, gap**2)
            try:
                rho, sig, L = compare(S, H, gap, roots, a, b, E + S * delta * M)
            except ArithmeticError as exc:
                raise ArithmeticError(f"panel {idx + 1} at {float(t)}: {exc}") from exc
            cx, cy = barriers(cq, H * cv, M, L)
            cq, cv = upper(cx), upper(max(cy, M + L * cx) / H)
            eq, ev = F(rho, S), F(sig, S)
            q = [F(int(z(1)), S) for z in p]
            v = [F(int(z.derivative()(1)), S * H) for z in p]
            t += H
            peakq = max(peakq, eq)
            peakv = max(peakv, ev)
            g.write(
                b" ".join([k, h, d, str(rho).encode("ascii"), str(sig).encode("ascii")])
                + b"\n"
            )
            g.writelines(rows)
            if idx % 100 == 99 or t == stop:
                print(
                    idx + 1,
                    round(float(t), 6),
                    "bits",
                    int(k) - rho.bit_length(),
                    "log2 amplification",
                    round(log2(cq), 3),
                    round(log2(cv), 3),
                    "elapsed",
                    round(monotonic() - start, 3),
                    flush=True,
                )
    if t != stop:
        raise ValueError("wrong end time")
    print(
        "radii",
        qball,
        vball,
        delta,
        "end",
        idx + 1,
        stop,
        float(eq),
        float(ev),
        "peak",
        float(peakq),
        float(peakv),
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("witness")
    p.add_argument("--out", required=True)
    p.add_argument("--stop", type=int, choices=(12, 49), required=True)
    a = p.parse_args()
    r = F(1, 1 << {12: 256, 49: 736}[a.stop])
    repriced(a.witness, a.out, a.stop, 2 * r, 2 * r, 7 * r)

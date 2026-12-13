"""Build a short Newton.Tight proposal directly from the 22 central inputs.

The generator is untrusted. Only the independent combined check can turn this
into a certificate. No precomputed times, visits, centers or jets are read.
The integer --cube b requests coordinate changes of radius 2^(-b).
Zero means the central input only. The central input is fixed.
"""

import argparse
from fractions import Fraction as F
from math import ceil as roundup
from math import isqrt, log2, sqrt
from pathlib import Path
from time import monotonic

from newton_fast import Jets
from newton_propose import PAIRS, dot, low
from newton_reprice import charge, norm
from newton_tight import compare
from newton_witness import distances, seven


def fit(p, w, q, v, H, S, eq, ev, delta):
    roots = []
    for j, (_, a, b) in enumerate(PAIRS):
        z = [p[3 * b + i] - p[3 * a + i] for i in range(3)]
        sq = low(dot(z, z))
        if sq <= 0 or low(w[j]) <= 0:
            return
        roots.append(isqrt(sq))
    gap = min(roots) * 1023 // 1024
    if gap < 1 or 36 * H**2 * F(S**3, gap**3) >= 11:
        return
    residual, _, slack = charge(S, H, p, w, gap)
    if min(roots) != isqrt(slack):
        raise ArithmeticError("unexpected radius")
    a = S * eq + norm([S * x - int(z[0]) for x, z in zip(q, p)]) + 1
    b = H * (S * ev + norm([S * x - int(z[1]) / H for x, z in zip(v, p)]))
    C = 2 * H**2 * F(S**2, gap**2)
    rho, sigma, _ = compare(S, H, gap, roots, a, b, residual + S * delta * C)
    return rho, sigma, gap


def generate(stop, bits, cube, safety, guard, out, quiet=15, clockbits=28):
    if not (
        0 < stop <= 2**16
        and 100 <= bits <= 4096
        and 0 <= cube <= 4096
        and 0 < safety < 0.45
        and 0 <= quiet <= 60
        and quiet + 30 <= guard <= 800
        and 16 <= clockbits <= 31
    ):
        raise ValueError("settings")
    m, G, q, v = seven()
    d = F(1, 1 << cube) if cube else F(0)
    delta = 7 * d
    eq = ev = 2 * d
    k = bits
    t = F(0)
    clock = 1 << clockbits
    jets = Jets(quiet)
    start = monotonic()
    worst = F(0)
    maxn = rows = steps = rejects = 0
    try:
        with Path(out).open("w") as f:
            while t < stop:
                if eq:
                    target = (
                        eq.denominator.bit_length() - eq.numerator.bit_length() + guard
                    )
                    k = min(k, max(96, 16 * ((target + 15) // 16)))
                S = 1 << k
                Q = [round(x * S) for x in q]
                V = [round(x * S) for x in v]
                a = min(distances(Q, S))
                if a <= 0:
                    raise ValueError("unresolved approach")
                # Round-off in an inverse cube is larger near a small root.
                jets.quiet = max(quiet, quiet + roundup(-5 * log2(a)))
                cap = roundup(k * 0.78) + 8
                h = max(1, int(clock * safety * sqrt(a**3 / 12)))
                while True:
                    H = min(F(h, clock), stop - t)
                    p, w = jets(m, G, Q, V, H, cap, S)
                    trial = fit(p, w, q, v, H, S, eq, ev, delta)
                    if trial is not None:
                        break
                    if h <= 1:
                        raise ArithmeticError("cannot resolve panel")
                    rejects += 1
                    h //= 2
                rho, sig, gap = trial
                eq, ev = F(rho, S), F(sig, S)
                q = [F(int(z(1)), S) for z in p]
                v = [F(int(z.derivative()(1)), S * H) for z in p]
                worst = max(worst, eq, ev)
                if k - rho.bit_length() < 30:
                    raise ArithmeticError(
                        f"fewer than 30 remaining bits at step {steps}"
                    )
                f.write(f"{k} {H} {gap} {rho} {sig}\n")
                f.writelines(" ".join(map(str, z.coeffs())) + "\n" for z in p + w)
                t += H
                steps += 1
                rows += jets.last
                maxn = max(maxn, jets.last - 1)
                if steps % 100 == 0 or t == stop:
                    print(
                        steps,
                        round(float(t), 6),
                        "scale",
                        k,
                        "good",
                        k - rho.bit_length(),
                        "degree",
                        jets.last - 1,
                        "MB",
                        round(f.tell() / 1e6, 2),
                        "elapsed",
                        round(monotonic() - start, 2),
                        flush=True,
                    )
    finally:
        jets.close()
    print(
        "end",
        steps,
        t,
        float(eq),
        float(ev),
        "worst",
        float(worst),
        "rows",
        rows,
        "maxdegree",
        maxn,
        "retries",
        rejects,
        "jetseconds",
        round(jets.took, 2),
    )


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--out", required=True)
    a.add_argument("--stop", type=F, default=F(12))
    a.add_argument("--bits", type=int, default=304)
    a.add_argument("--cube", type=int, default=256)
    a.add_argument("--safety", type=float, default=0.125)
    a.add_argument("--guard", type=int, default=80)
    a.add_argument("--quiet", type=int, default=15)
    a.add_argument("--clockbits", type=int, default=28)
    generate(**vars(a.parse_args()))

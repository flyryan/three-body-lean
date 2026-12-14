"""Interval check of the Pythagorean orbit up to 72.

Use only the time steps and nine position polynomials. Reconstruct the
forces analytically on complex disks, and propagate errors using a
hyperbolic comparison. Ignore all proposed error bounds, minimum distances
and reciprocal polynomials. No Lean output or terminal box is an input.
"""

from argparse import ArgumentParser
from pathlib import Path
from time import monotonic

import newton_disks as d
from flint import arb as R
from flint import arb_poly as P
from flint import ctx
from flint import fmpq as Q


def positions(filename):
    with filename.open() as src:
        for num, head in enumerate(src, 1):
            k, h, _, _, _ = head.split()
            k = int(k)
            d.require(64 <= k <= 4096 and Q(h) > 0, f"step header {num}")
            ctx.prec = k + 104
            scale = 1 << k
            p = []
            for _ in range(9):
                line = src.readline()
                d.require(bool(line), "missing coordinate")
                p.append(P([R(int(a)) / scale for a in line.split()]))
            for _ in range(3):
                d.require(bool(src.readline()), "missing auxiliary row")
            yield num, Q(h), p


def compare(a, b, e, L):
    # Local variable u in [0,1]. If the acceleration error is at most
    # e + L * position error, solve w''=e+L*w, w(0)=a and w'(0)=b.
    # Positive coefficients give the largest value and slope at u=1.
    d.require(a >= 0 and b >= 0 and e >= 0 and L > 0, "comparison inputs")
    s = L.sqrt()
    c = s.cosh()
    m = s.sinh() / s
    r = a + b * m + (e + L * a) * (c - 1) / L
    v = b * c + (e + L * a) * m
    d.require(r.is_finite() and v.is_finite(), "comparison overflow")
    return r.upper(), v.upper()


def check_state(x, v):
    for got, want in zip(d.invariants(x, v), [0] * 9 + [Q(-769, 60)], strict=True):
        d.require(got.lower().fmpq() <= want <= got.upper().fmpq(), "conservation")


def terminal(x, v):
    def pair(q):
        return d.delta(q, 1, 2)

    def outer(q):
        return [q[j] - (4 * q[3 + j] + 5 * q[6 + j]) / 9 for j in range(3)]

    b, p = pair(x), pair(v)
    y, w = outer(x), outer(v)
    r = d.dot(b, b).sqrt()
    a = d.dot(y, y).sqrt()
    outward = d.dot(y, w) / a
    spin = b[0] * p[1] - b[1] * p[0]
    d.require(
        r > 0 and r < 2 and a > 32 and outward > 2 and abs(spin) > R(1) / 4,
        "terminal escape inequalities",
    )
    for label, u in zip(
        ("inner distance", "outer distance", "outward speed", "turn"),
        (r, a, outward, spin),
        strict=True,
    ):
        print(label, u.str(15))


def verify(filename):
    ctx.prec = 1536
    ctx.cap = 8192
    q = list(map(R, d.X0))
    v = [R(0)] * 9
    eq = ev = R(0)
    lower = R(3)
    t = Q(0)
    start = monotonic()
    count = 0
    check_state(q, v)
    for n, delta, p in positions(filename):
        h = R(delta)
        u = [a.derivative() * (1 / h) for a in p]
        a = eq + d.mismatch(q, [z[0] for z in p])
        b = ev + d.mismatch(v, [z[0] for z in u])
        e, L, gap, _ = d.residual(h, p)
        eq, dv = compare(a.upper(), (h * b).upper(), e, L)
        ev = (dv / h).upper()
        # d.residual reserves 2^-24 of each distance for uncertainty.
        d.require(2 * eq < gap * R(2) ** (-24), f"error tube at {n}")
        d.require(gap > R(1) / 2500, f"separation at {n}")
        lower = lower.min(gap)
        for z in (R(1) / 2, R(1)):
            q = [a(z) for a in p]
            v = [a(z) for a in u]
            x = [a + R(0, eq) for a in q]
            w = [a + R(0, ev) for a in v]
            check_state(x, w)
            count += 10
        t += delta
        if n == 1 or n % 100 == 0 or t >= 72:
            print(
                n,
                "time",
                float(t),
                "error",
                eq.str(3),
                ev.str(3),
                "minimum",
                lower.str(8),
                "elapsed",
                round(monotonic() - start, 1),
                flush=True,
            )
    d.require(t == 72, "exact final time")
    terminal(x, w)
    print("PASS", n, "steps,", count, "conservation checks, 4 exit tests")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("trajectory", type=Path)
    verify(ap.parse_args().trajectory)

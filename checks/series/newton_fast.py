"""Generate a long candidate trajectory with variable precision.

Compile newton_jets.cpp into .local/newton_jets first. Check every step
with RunTwelve.lean before using the trajectory.
"""

import argparse
import subprocess
from fractions import Fraction as F
from math import sqrt
from pathlib import Path
from time import monotonic

import newton_witness as ref


class Jets:
    def __init__(self, quiet, *, products=False):
        self.products = products
        self.quiet = quiet
        self.child = subprocess.Popen(
            [str(Path(".local/newton_jets").resolve(strict=True))]
            + (["--products"] if products else []),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            bufsize=1 << 20,
        )
        self.calls = 0
        self.rows = 0
        self.took = 0

    def close(self):
        self.child.stdin.close()
        self.child.stdout.close()
        if self.child.wait() != 0:
            raise RuntimeError("jet process failed")

    def __call__(self, m, G, q, v, H, n, D):
        start = monotonic()
        extra = ()
        if self.products:
            mu = [G * x * D for x in m]
            if len(mu) != 3 or any(z <= 0 or z != int(z) for z in mu):
                raise ValueError("positive products must be exactly representable")
            extra = tuple(map(int, mu))
        elif m != (3, 4, 5) or G != 1:
            raise ValueError("wrong initial system")
        k = D.bit_length() - 1
        if not (D == 1 << k and 2 <= n <= 32768 and k >= 8):
            raise ValueError("scale or degree")
        if not (0 < H.numerator < 2**32 and 0 < H.denominator < 2**32):
            raise ValueError("step must fit unsigned 32-bit integers")
        s = f"{k} {n} {H.numerator} {H.denominator} {self.quiet} "
        self.child.stdin.write(
            (s + " ".join(format(x, "x") for x in (*q, *v, *extra)) + "\n").encode(
                "ascii"
            )
        )
        self.child.stdin.flush()
        cols = []
        last = None
        for j in range(12):
            data = self.child.stdout.readline().split()
            if len(data) < 3 or len(data) > n + 1:
                raise RuntimeError("bad jet")
            if j and last != len(data):
                raise RuntimeError("jet lengths differ")
            last = len(data)
            cols.append(ref.P([int(x, 16) for x in data]))
        self.calls += 1
        self.rows += last
        self.last = last
        self.took += monotonic() - start
        return cols[:9], cols[9:]


def shrink(a, err, shift):
    # All input coordinates are signed integers on the old grid.
    # Pay the l1 displacement of the most affected 3-vector.
    base = 1 << shift
    b = [z >> shift for z in a]
    extra = max(
        sum(abs(a[i + j] - base * b[i + j]) for j in range(3)) for i in (0, 3, 6)
    )
    return b, (err + extra + base - 1) // base


def generate(stop, k0, tau, quiet, guard, minimum, out, degree=None, adaptive=False):
    if not (
        0 < stop <= 10**6
        and 8 <= minimum <= k0 <= 8192
        and 0 < tau < 1
        and 0 <= quiet <= 8192
        and (guard == 0 or guard >= quiet + 24)
    ):
        raise ValueError("invalid settings")
    m, G, P, V = ref.seven()
    k = k0
    D = 1 << k
    q = [int(x * D) for x in P]
    v = [int(x * D) for x in V]
    eq = 0
    ev = 3
    count = 0
    rejected = 0
    t = F(0)
    clock = 1 << 28
    start = monotonic()
    jets = Jets(quiet)
    # Use the same discrepancy bounds and error propagation at every precision.
    rows = 0
    degrees = 0
    least = F(10**6)
    peak = F(0)
    try:
        with Path(out).open("w") as f:
            while t < stop:
                if guard and eq:
                    target = ((k - eq.bit_length() + guard + 15) // 16) * 16
                    knext = min(k, max(minimum, target))
                    if knext < k:
                        q, eq = shrink(q, eq, k - knext)
                        v, ev = shrink(v, ev, k - knext)
                        k = knext
                        D = 1 << k
                ds = ref.distances(q, D)
                a = min(ds)
                h = max(1, int(tau * sqrt(a**3 / 12) * clock))
                n = degree or ((k * 2 + 2) // 3 + 24)
                if adaptive and eq:
                    n = min(n, max(22, ((k - eq.bit_length() + 30) * 10 + 17) // 18))
                while True:
                    H = min(F(h, clock), stop - t)
                    sol = ref.step(m, G, q, v, eq, ev, H, n, D, propose=jets)
                    if sol is not None:
                        break
                    rejected += 1
                    if h <= 1:
                        raise ArithmeticError("minimum step")
                    h //= 2
                p, w, d, rho, sigma, L, q, v, ev = sol
                eq = rho
                if k - rho.bit_length() < 32:
                    raise ArithmeticError("fewer than 32 good bits")
                least = min(least, F(d, D))
                peak = max(peak, F(rho, D))
                f.write(f"{k} {H} {d} {rho} {sigma}\n")
                f.writelines(
                    " ".join(str(int(y)) for y in z.coeffs()) + "\n" for z in p + w
                )
                t += H
                count += 1
                rows += jets.last
                degrees = max(degrees, jets.last - 1)
                if count % 20 == 1 or t == stop:
                    f.flush()
                    print(
                        count,
                        float(t),
                        float(H),
                        "lower",
                        round(d / D, 9),
                        "grid",
                        k,
                        "bits",
                        k - rho.bit_length(),
                        "n",
                        jets.last - 1,
                        "L",
                        round(float(L), 4),
                        "MB",
                        round(f.tell() / 1e6, 2),
                        "elapsed",
                        round(monotonic() - start, 3),
                        flush=True,
                    )
    finally:
        jets.close()
    print(
        "complete",
        count,
        "steps",
        rejected,
        "retries",
        rows,
        "nominal rows",
        k - eq.bit_length(),
        "bits, maximum degree",
        degrees,
        "taylor seconds",
        round(jets.took, 3),
        flush=True,
    )
    print("minimum clearance", float(least), "max position radius", float(peak))
    print([z / D for z in q])
    print([z / D for z in v])


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--bits", type=int, default=1200)
    a.add_argument("--safety", type=float, default=0.125)
    a.add_argument("--stop", type=F, default=F(49))
    a.add_argument("--out", required=True)
    a.add_argument("--quiet", type=int, default=22)
    a.add_argument("--guard", type=int, default=80)
    a.add_argument("--minimum", type=int, default=192)
    a.add_argument("--degree", type=int)
    a.add_argument("--adaptive", action="store_true")
    b = a.parse_args()
    generate(
        b.stop,
        b.bits,
        b.safety,
        b.quiet,
        b.guard,
        b.minimum,
        b.out,
        b.degree,
        b.adaptive,
    )

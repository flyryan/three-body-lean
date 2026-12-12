"""Seven encounters at a declared precision, with a uniform work theorem.

This point calculation reads no prior trajectory, event cells, or table of
solutions. Its advance guarantee uses the independently verifiable family
proof in research/verify_priced_seven.py. Only queries in the specified cube
around the physical benchmark are covered.

python3 -m src.priced_seven --plan --bits 40
python3 -m src.priced_seven --bits 40
"""

from __future__ import annotations

import argparse
import subprocess
from dataclasses import dataclass
from fractions import Fraction as F
from types import SimpleNamespace

from . import affine_launch as al
from . import global_events as ge
from . import global_flow as gf
from . import global_taylor as gt
from . import global_variations as gv
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _ceil_div, _rational

M = (3, 4, 5)
Q = ((1, 3, 0), (-2, -1, 0), (1, -1, 0))
V = ((F(1, 10**6), 0, F(1, 1000)), (F(-3, 4000000), 0, F(-2, 1000)), (0, 0, F(1, 1000)))
CENTER = (*gf.flatten(Q), *gf.flatten(V), *M, 1)
RADIUS = F(1, 65536)
COUNT = 864
STEP = F(1, 12)
TOL_EXTRA = 34
MAX_BITS = 5900


def pack(q, v, m, G):
    if (
        len(q) != 3
        or len(v) != 3
        or not all(len(r) == 3 for r in tuple(q) + tuple(v))
        or len(m) != 3
    ):
        raise ValueError("Need three positions, velocities and masses")
    return tuple(map(_rational, (*gf.flatten(q), *gf.flatten(v), *m, G)))


def check_values(values):
    x = tuple(map(_rational, values))
    if len(x) != 22 or any(abs(a - b) > RADIUS for a, b in zip(x, CENTER)):
        raise ValueError("Outside the certified neighborhood")
    return x


def unpack(values):
    x = check_values(values)
    return (
        tuple(x[i : i + 3] for i in (0, 3, 6)),
        tuple(x[i : i + 3] for i in (9, 12, 15)),
        x[18:21],
        x[21],
    )


def mag(x):
    return max(-x.lo, x.hi)


@dataclass(frozen=True)
class Uniform:
    """Outer range of dyadic interval evaluations, with their width bound.

    One unit of w can be any dyadic step at least as large as the roundoff
    unit. Using a lower precision for the outer boxes nests all finer grids.
    """

    c: I
    w: int

    @property
    def hull(self):
        return self.c

    def scalar(self, x):
        if isinstance(x, Uniform):
            return x
        if type(x) is not int:
            raise ValueError("Only integer constants")
        return Uniform(I.point(x, self.c.bits), 0)

    def __neg__(self):
        return Uniform(-self.c, self.w)

    def __add__(self, x):
        y = self.scalar(x)
        return Uniform(self.c + y.c, self.w + y.w)

    __radd__ = __add__

    def __sub__(self, x):
        return self + -x

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        y = self.scalar(x)
        v = _ceil_div(mag(self.c) * y.w + mag(y.c) * self.w, 1 << self.c.bits)
        return Uniform(self.c * y.c, v + 2)

    __rmul__ = __mul__

    def square(self):
        return self * self

    def __truediv__(self, x):
        if type(x) is not int or x <= 0:
            raise ValueError("Need positive integer divisor")
        return Uniform(self.c / x, _ceil_div(self.w, x) + 2)

    def reciprocal(self):
        inv = self.c.reciprocal()
        return Uniform(
            inv, _ceil_div(mag(inv) ** 2 * self.w, 1 << (2 * self.c.bits)) + 2
        )

    def sqrt(self):
        y = self.c.sqrt()
        if y.lo <= 0:
            raise UnverifiedStep("Square root not separated")
        return Uniform(y, _ceil_div(self.w << y.bits, 2 * y.lo) + 2)


def initial(values, bits, *, radius=0):
    z = [Uniform(I.bounds(a - radius, a + radius, bits), 1) for a in values]
    return al.lift_axes(z, positive_section=True)


@dataclass(frozen=True)
class Budget:
    bits: int
    degree: int
    precision: int
    cells: int
    bisections: int
    product_terms: int
    point_probes: int


def plan(values=CENTER, bits=40):
    """Allocate an entire point query without computing a trajectory."""
    check_values(values)
    if type(bits) is not int or not 1 <= bits <= MAX_BITS:
        raise ValueError(f"Use an integer precision from 1 to {MAX_BITS} bits")
    b = max(40, bits)
    n = _ceil_div(b + 164, 3)
    p = 3 * n + n.bit_length() + 80
    graph, _ = gv._augmented_graph(p)
    terms = COUNT * sum(a[0] == "mul" for a in graph) * (n + 1) * (n + 2) // 2
    return Budget(b, n, p, COUNT, b + 6, terms, COUNT + 1 + 7 * (b + 7))


def _read(row, precision, x, radius):
    """Fixed point Horner with floor at each stage."""
    if x == 1:
        z = sum(row)
    elif x == 0:
        z = row[0]
    else:
        z = row[-1]
        p, q = x.numerator, x.denominator
        for v in reversed(row[:-1]):
            z = v + (p * z) // q
    return I(z - radius, z + radius, precision)


def sample(p, budget, z):
    bits = budget.precision
    r = 1 << (bits - budget.bits - TOL_EXTRA)
    a = tuple(_read(row, bits, z, r) for row in p)
    d = SimpleNamespace(bits=bits, coeff=a[gf.N : -1], C=a[-1])
    return d, a[: gf.N]


@dataclass(frozen=True)
class Event:
    pair: tuple
    time: I
    distance: I
    cell: int
    probes: int


def _narrow(rows, budget, cell, i):
    a, b = F(0), F(1)
    for k in range(budget.bisections + 1):
        x = (a + b) / 2
        d, y = sample(rows, budget, x)
        g = ge.radial(d, y, i)
        if k == budget.bisections or g.contains(0):
            # By the preflight a sign-ambiguous evaluation is always
            # within the output tolerance, even when the root is dyadic.
            def read(j):
                mid = (j.lo + j.hi) // 2
                z = 1 << (j.bits - budget.bits - 1)
                return I(mid - z, mid + z, j.bits)

            return Event(
                tuple(sorted(gf.EDGES[i])),
                read(y[-1]),
                read(ge.distance(y, i)),
                cell,
                k + 1,
            )
        if g.hi < 0:
            a = x
        else:
            b = x
    raise RuntimeError("Exceeded bisection bound")


def _candidate(prev, curr, i):
    f, p = prev
    g, q = curr
    return (
        p[-1].lo > 0
        and q[-1].upper < 12
        and ge.radial(f, p, i).hi < 0 < ge.radial(g, q, i).lo
        and max(ge.distance(p, i).upper, ge.distance(q, i).upper) < F(3, 5)
    )


def _scan(proc, budget):
    prev = None
    events = []
    for j in range(budget.cells):
        rows = []
        for _ in range(gf.N + 10):
            row = tuple(int(x, 16) for x in proc.stdout.readline().split())
            if len(row) != budget.degree + 1:
                raise RuntimeError("Incomplete polynomial")
            rows.append(row)
        if prev is None:
            prev = sample(rows, budget, F(0))
        curr = sample(rows, budget, F(1))
        for i in range(3):
            if _candidate(prev, curr, i):
                events.append(_narrow(rows, budget, j, i))
        prev = curr
    if (
        proc.stdout.read()
        or len(events) != 7
        or any(a.time.hi >= b.time.lo for a, b in zip(events, events[1:]))
    ):
        raise RuntimeError("Broken seven-event preflight invariant")
    return tuple(events)


def solve(values=CENTER, bits=40):
    """Compute seven time/distance intervals of width <= 2**(-bits)."""
    x = check_values(values)
    budget = plan(x, bits)
    p = budget.precision
    y = initial(x, p)
    if max(a.c.hi - a.c.lo for a in y) > 1 << 30:
        raise RuntimeError("Invalid lift precision")
    nodes, outputs = gv._augmented_graph(p)
    args = (
        len(outputs),
        len(nodes),
        p,
        budget.degree,
        1,
        budget.cells,
        0,
        STEP.numerator,
        STEP.denominator,
    )
    lines = [" ".join(map(str, args)), *gt._serialize_graph(nodes, outputs)]
    lines.append(" ".join(map(str, (budget.cells, *range(budget.cells)))))
    lines.append(" ".join(str((x.c.lo + x.c.hi) // 2) for x in y))
    _, exe = gt._backend()
    # Stream one cell at a time. Keep no trajectory after a query.
    with subprocess.Popen(
        [str(exe), "priced"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    ) as proc:
        try:
            proc.stdin.write("\n".join(lines) + "\n")
            proc.stdin.close()
            events = _scan(proc, budget)
            if proc.wait() != 0:
                raise RuntimeError(proc.stderr.read())
        except BaseException:
            proc.kill()
            proc.wait()
            raise
    return events


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--bits", type=int, default=40)
    parser.add_argument("--corner", type=int, choices=(-1, 0, 1), default=0)
    options = parser.parse_args()
    x = tuple(q + options.corner * RADIUS * (-1) ** i for i, q in enumerate(CENTER))
    print(plan(x, options.bits), flush=True)
    if not options.plan:
        for e in solve(x, options.bits):
            print(
                e.pair,
                e.cell,
                f"{float(e.time.lower):.15g}",
                f"{float(e.distance.lower):.15g}",
                "width",
                float(e.distance.width),
                "probes",
                e.probes,
                flush=True,
            )


if __name__ == "__main__":
    main()

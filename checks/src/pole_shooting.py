"""Verify collapse velocities by shooting from the equilateral collision chart.

Approximate roots are just proposals. The existence and local uniqueness proof
uses a chart tail, two residual integrations and a contraction of the shooting
equations on a closed parameter square.
"""

from __future__ import annotations

import subprocess
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import factorial

from . import global_taylor as gt
from .planar_regularized import _Graph
from .pole_series import N, abs_upper, dot, mid
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


def exp_minus(t):
    """Dyadic enclosure of exp(-t) by a reduced alternating sum."""
    if t.lo < 0:
        raise ValueError("Negative exponent argument")
    p = 0
    while t.hi > 1 << t.bits:
        t = t / 2
        p += 1
    n = 4
    while factorial(n + 1) < (1 << t.bits):
        n += 1
    a = I.point(1, t.bits)
    for k in reversed(range(1, n + 1)):
        a = 1 - t * a / k
    a += I(-1, 1, t.bits)
    for _ in range(p):
        a = a.square()
    return a


@dataclass(frozen=True)
class Target:
    radius: I
    energy: F
    shape: tuple
    x: tuple
    y: tuple
    orientation: int

    @property
    def k(self):
        return self.energy * self.radius


def target(d, positions, energy):
    if len(positions) != 3 or any(len(z) != 2 for z in positions):
        raise ValueError("Need a labelled planar placement")
    q = tuple(tuple(map(_rational, z)) for z in positions)

    def dot0(a, b):
        return sum(x * y for x, y in zip(a, b, strict=True))

    m = d.masses
    A = tuple(v - u for u, v in zip(q[0], q[1]))
    B = tuple(v - (m[0] * s + m[1] * u) / (m[0] + m[1]) for s, u, v in zip(*q))
    det = A[0] * B[1] - A[1] * B[0]
    if not det:
        raise ValueError("Collinear endpoint")
    r2 = d.mu * dot0(A, A) + d.nu * dot0(B, B)
    r = I.point(r2, d.bits).sqrt()
    m1 = I.point(d.mu / r2, d.bits).sqrt()
    m2 = I.point(d.nu / r2, d.bits).sqrt()
    factor = I.point(d.mu * d.nu / (r2 * r2), d.bits).sqrt() * 2
    shape = (
        I.point((d.mu * dot0(A, A) - d.nu * dot0(B, B)) / r2, d.bits),
        factor * dot0(A, B),
        factor * abs(det),
    )
    return Target(
        r,
        _rational(energy),
        shape,
        tuple(m1 * a for a in A),
        tuple(m2 * b for b in B),
        1 if det > 0 else -1,
    )


@lru_cache(maxsize=8)
def jet_graph(d):
    """Polynomial field and its action on two arbitrary tangent columns."""
    nodes, outputs = d.graph()
    g = _Graph(d.bits)
    values = [g.node("input", j) for j in range(N * 3)]
    dual = [tuple(values[j + l * N] for l in range(3)) for j in range(N)]
    zero = g.coerce(0)
    for op, *args in nodes[N:]:
        if op == "add":
            a, b = args
            h = tuple(v + w for v, w in zip(dual[a], dual[b]))
        elif op == "scale":
            a, t = args
            h = tuple(v * t for v in dual[a])
        elif op == "constant":
            h = (g.coerce(args[0]), zero, zero)
        elif op == "mul":
            a, b = args
            x, y = dual[a], dual[b]
            h = (x[0] * y[0], x[1] * y[0] + x[0] * y[1], x[2] * y[0] + x[0] * y[2])
        else:
            raise ValueError("Bad graph node")
        dual.append(h)
    out = tuple(dual[k][j].index for j in range(3) for k in outputs)
    return tuple(g.nodes), out


def seed(chart, t, A, length, margin, *, derivatives):
    rate1, rate2, _ = chart.rates
    b = chart.system.bits
    u, v = exp_minus(rate1 * length), exp_minus(rate2 * length)
    params = (u * A[0], v * A[1], t.k * exp_minus(I.point(length, b)))
    rows = chart.evaluate(params, margin, derivatives=derivatives)
    if not derivatives:
        return rows[0]
    return rows[0] + tuple(w * u for w in rows[1]) + tuple(w * v for w in rows[2])


def guess(nodes, out, initial, width, count, order):
    """No bound or status is inferred from this approximate endpoint."""
    options = (
        len(initial),
        len(nodes),
        initial[0].bits,
        order,
        1,
        count,
        0,
        width.numerator,
        width.denominator,
    )
    lines = [
        " ".join(map(str, options)),
        *gt._serialize_graph(nodes, out),
        *(f"{x.lo} {x.hi}" for x in initial),
    ]
    _, exe = gt._backend()
    r = subprocess.run(
        [str(exe), "proposal"],
        input="\n".join(lines) + "\n",
        capture_output=True,
        text=True,
    )
    if r.returncode:
        raise ValueError(r.stderr)
    w = r.stdout.split()
    if w[0] != "proposal" or len(w) != len(initial) + 1:
        raise ValueError("Unexpected proposal")
    return tuple(F(int(x, 16), 1 << initial[0].bits) for x in w[1:])


def inverse(a, b, c, d):
    det = a * d - b * c
    return (d / det, -b / det), (-c / det, a / det)


def correction(state, t, sign, ax=(1, 2)):
    i, j = ax
    m = inverse(*(state[n] for n in (N + i, 2 * N + i, N + j, 2 * N + j)))
    f = state[i] - mid(t.shape[i]), state[j] - mid(t.shape[j]) * sign
    return tuple(dot(row, f) for row in m)


def proposal(chart, t, A, sign, length, margin, *, schedule):
    """Polish two shooting coordinates, at successively higher Taylor orders."""
    g = jet_graph(chart.system)
    A = tuple(map(_rational, A))
    for count, order, digits in schedule:
        init = seed(chart, t, A, length, margin, derivatives=True)
        w = guess(*g, init, F(length, count), count, order)
        delta = correction(w, t, sign)
        z = 10**digits
        A = tuple(F(round((a - b) * z), z) for a, b in zip(A, delta))
    return A


def velocities(d, t, sign, end):
    # Recover the unique horizontal velocity from a shape derivative and
    # the radial rate; then reverse it at the specified physical placement.
    w1, w2, w3 = end[3], end[4], end[5] * t.orientation * sign
    x, y = t.x, t.y
    third = (y[1], -y[0], -x[1], x[0])
    a, b, c, e = tuple(
        (w1 * l + w2 * j + w3 * k) / 2
        for l, j, k in zip(x + (-y[0], -y[1]), y + x, third, strict=True)
    )
    v = end[6].reciprocal()
    dx = tuple(
        -(v * r + z) * (t.radius * d.mu).sqrt().reciprocal() for r, z in zip(x, (a, b))
    )
    dy = tuple(
        -(v * r + z) * (t.radius * d.nu).sqrt().reciprocal() for r, z in zip(y, (c, e))
    )
    m = d.masses
    cm = tuple(-s * m[2] / sum(m) for s in dy)
    return (
        tuple(z - l * m[1] / (m[0] + m[1]) for z, l in zip(cm, dx)),
        tuple(z + l * m[0] / (m[0] + m[1]) for z, l in zip(cm, dx)),
        tuple(z + l for z, l in zip(cm, dy)),
    )


@dataclass(frozen=True)
class Result:
    center: tuple
    radius: F
    sign: int
    contraction: F
    image: F
    velocities: tuple
    duration: I
    end: tuple
    cells: tuple


def verify(
    chart,
    t,
    A,
    sign,
    *,
    length,
    margin,
    radius,
    count,
    order,
    jet_order=None,
    pieces=2,
    guard_bits=6,
    jet_guard_bits=4,
):
    """Prove one zero and uniqueness inside the two-parameter square."""
    d = chart.system
    A = tuple(map(_rational, A))
    length, margin, radius = map(_rational, (length, margin, radius))
    if min(radius, length, margin) <= 0 or len(A) != 2 or sign not in (-1, 1):
        raise ValueError("Bad shooting test")
    if t.shape[0].lo <= 0:
        raise ValueError("This residual chart requires positive first disk coordinate")
    step = length / count
    square = tuple(I.bounds(a - radius, a + radius, d.bits) for a in A)
    base = seed(chart, t, A, length, margin, derivatives=False)
    init = seed(chart, t, square, length, margin, derivatives=True)
    path = gt.integrate_graph(
        *d.graph(), base, step, count, order, pieces=pieces, guard_bits=guard_bits
    )
    jet = gt.integrate_graph(
        *jet_graph(d),
        init,
        step,
        count,
        jet_order or order,
        pieces=pieces,
        guard_bits=jet_guard_bits,
    )
    c = path[-1].endpoint()
    y = jet[-1].endpoint()
    if y[0].lo <= 0:
        raise UnverifiedStep("Wrong hemisphere of the terminal residual chart")
    residual = c[1] - t.shape[1], c[2] - sign * t.shape[2]
    J = ((y[N + 1], y[2 * N + 1]), (y[N + 2], y[2 * N + 2]))
    a, b = inverse(*(mid(z) for row in J for z in row))
    displacement = max(abs_upper(dot(residual, row)) for row in (a, b))
    contraction = max(
        sum(abs_upper(dot(col, row) - int(i == j)) for j, col in enumerate(zip(*J)))
        for i, row in enumerate((a, b))
    )
    image = displacement + contraction * radius
    if image >= radius:
        raise UnverifiedStep(
            "Contraction test failed: "
            f"factor {float(contraction):.4g}, image/radius {float(image / radius):.4g}, "
            f"shift {float(displacement):.4g}"
        )
    end = y[:N]
    if any(any(z.lo <= 0 for z in cell.box()[6:10]) for cell in jet):
        raise UnverifiedStep(
            "Positive expansion and gaps not certified through every cell"
        )
    if any(z.lo <= 0 for z in end[6:10] + (end[11],)):
        raise UnverifiedStep("Positive clock, speed and distances not certified")
    duration = end[-1] * t.radius * t.radius.sqrt()
    return Result(
        A,
        radius,
        sign,
        contraction,
        image,
        velocities(d, t, sign, end),
        duration,
        end,
        jet,
    )

"""A posteriori propagation of boxes by signed variational matrices.

A nominal chain is required. Its certified error is included separately.
The linearized equations are used inside a check on the full nonlinear field.
"""

from __future__ import annotations

import subprocess
from dataclasses import replace

from . import global_flow as gf
from . import global_taylor as gt
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _ceil_div


def reduced_step(step, bits, order):
    """Return dyadic P of degree order and a bound for |nominal-P|."""
    if bits > step.bits or bits < 32:
        raise ValueError("Variation precision out of range")
    scale = 1 << (step.bits - bits)
    for p, r in zip(step.coefficients, step.radii, strict=True):
        if r < 0 or len(p) <= order:
            raise ValueError("Unusable nominal polynomial")
        q = tuple((a + scale // 2) // scale for a in p[: order + 1])
        b = (
            r
            + sum(map(abs, p[order + 1 :]))
            + sum(abs(x - y * scale) for x, y in zip(p[: order + 1], q, strict=True))
        )
        yield (_ceil_div(b, scale), *q)


def transport(
    nodes, outputs, steps, radii, *, bits, order, guard_bits=2, generators=None
):
    """Return coordinate bounds about the nominal solution or None per box.

    Each row of radii is already in ulps of 2**-bits. Steps, graph constants,
    and returned bounds use the nominal precision.
    """
    if not steps or not radii:
        raise ValueError("No chain or boxes")
    n = len(outputs)
    h, b = steps[0].width, steps[0].bits
    if not (1 <= order <= 512 and 0 <= guard_bits <= bits <= b and bits >= 32 and h):
        raise ValueError("Invalid parameters")
    if any(s.width != h or s.bits != b or len(s.coefficients) != n for s in steps):
        raise ValueError("Inconsistent chain")
    if any(len(r) != n or any(type(z) is not int or z < 0 for z in r) for r in radii):
        raise ValueError("Expected nonnegative integer radii")
    graph = []
    for row in nodes:
        if row[0] in ("constant", "scale"):
            c = row[-1]
            if c.bits != b:
                raise ValueError("Precision mismatch")
            row = (*row[:-1], I.bounds(c.lower, c.upper, bits))
        graph.append(row)
    options = (
        n,
        len(graph),
        bits,
        order,
        1,
        len(steps),
        guard_bits,
        h.numerator,
        h.denominator,
    )
    lines = [
        " ".join(map(str, options)),
        *gt._serialize_graph(graph, outputs),
        str(len(radii)),
    ]
    lines.extend(" ".join(map(str, r)) for r in radii)
    if generators is not None:
        if len(generators) != len(radii) or not generators or not generators[0]:
            raise ValueError("Need one matrix per test")
        cols = len(generators[0])
        if any(
            len(m) != cols
            or any(len(c) != n or any(type(x) is not int for x in c) for c in m)
            for m in generators
        ):
            raise ValueError("Bad generator dimensions")
        lines.append(str(cols))
        lines.extend(" ".join(map(str, c)) for m in generators for c in m)
    for step in steps:
        lines.extend(" ".join(map(str, row)) for row in reduced_step(step, bits, order))
    _, exe = gt._backend()
    run = subprocess.run(
        [str(exe), "affine" if generators is not None else "variation"],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
    )
    if run.returncode:
        raise UnverifiedStep(run.stderr.strip() or "Variation proof failed")
    rows = run.stdout.splitlines()
    if len(rows) != len(steps) * len(radii):
        raise RuntimeError("Incomplete variation bounds")
    proof = []
    for j in range(len(radii)):
        batch = rows[j :: len(radii)]
        if "!" in batch:
            proof.append(None)
            continue
        tubes = []
        for row in batch:
            t = tuple(int(x, 16) for x in row.split())
            if (
                len(t) != n * (1 + int(generators is not None))
                or min(t) < 0
                or not 0 < min(t[:n]) <= max(t) < 1 << (bits - guard_bits)
            ):
                raise RuntimeError("Corrupt variation bounds")
            tubes.append(tuple(z << (b - bits) for z in t))
        proof.append(tuple(tubes))
    return tuple(proof)


def distance(x, y, bits):
    if x.bits != y.bits or x.bits < bits:
        raise ValueError("Inconsistent precision")
    return _ceil_div(max(x.hi - y.lo, y.hi - x.lo), 1 << (x.bits - bits))


def widen(steps, tubes):
    if tubes is None:
        raise UnverifiedStep("The nonlinear variation bounds did not close")
    return tuple(
        replace(s, radii=tuple(a + b for a, b in zip(s.radii, rad, strict=True)))
        for s, rad in zip(steps, tubes, strict=True)
    )


def thicken(data, steps, boxes, *, bits=96, order=16, guard_bits=2):
    """Widen a chain to sets of initial data with the same field."""
    if any((d.bits, d.coeff, d.C) != (data.bits, data.coeff, data.C) for d in boxes):
        raise ValueError("Varying coefficients need to be added as state variables")
    radii = [
        tuple(distance(x, y, bits) for x, y in zip(data.state, d.state, strict=True))
        for d in boxes
    ]
    nodes, outputs = gf.graph(data.coeff, data.C)
    bounds = transport(
        nodes, outputs, steps, radii, bits=bits, order=order, guard_bits=guard_bits
    )
    return tuple(None if tube is None else widen(steps, tube) for tube in bounds)


def tighten(data, chain, event, rounds=12):
    """Contract an already certified monotone bracket by interval Newton."""
    from . import global_events as ge

    s = chain[event.cell]
    i = tuple(tuple(sorted(e)) for e in gf.EDGES).index(event.pair)
    lo, hi = event.left, event.right
    slope = event.slope
    if slope.lo <= 0 or s.width <= 0:
        raise ValueError("Expected a monotone forward root")
    for _ in range(rounds):
        m = (lo + hi) / 2
        g = ge.radial(data, s.box(m, m), i)
        z = m - g * slope.reciprocal() / s.width
        a, b = max(lo, z.lower), min(hi, z.upper)
        if a > b:
            raise UnverifiedStep("Inconsistent root data")
        if (a, b) == (lo, hi):
            break
        lo, hi = a, b
        narrow = ge.radial(data, s.box(lo, hi), i, slope=True)
        slope = I(max(narrow.lo, slope.lo), min(narrow.hi, slope.hi), data.bits)
    hull = s.box(lo, hi)
    return replace(
        event,
        time=hull[-1],
        distance=ge.distance(hull, i),
        slope=slope,
        left=lo,
        right=hi,
    )


def _augmented_graph(bits):
    from .planar_regularized import _Graph

    ag = _Graph(bits)
    w = tuple(ag.node("input", i) for i in range(gf.N + 10))
    out = gf.field(w[: gf.N], w[gf.N : -1], w[-1])
    return tuple(ag.nodes) + (("constant", I.point(0, bits)),), tuple(
        a.index for a in out
    ) + (len(ag.nodes),) * 10


def _parameter_step(step, coeff):
    p, r = [], []
    for c in coeff:
        mid = (c.lo + c.hi) // 2
        p.append((mid,) + (0,) * (len(step.coefficients[0]) - 1))
        r.append(c.hi - mid)
    return replace(
        step,
        coefficients=step.coefficients + tuple(p),
        radii=step.radii + tuple(r),
        residuals=step.residuals + (0,) * len(r),
    )


def thicken_parameters(data, steps, boxes, *, bits=96, order=14, guard_bits=2):
    """Include variations of mass and gravity by augmenting the state."""
    params = data.coeff + (data.C,)
    nominal = data.state + params
    aug = tuple(_parameter_step(s, params) for s in steps)
    nodes, outputs = _augmented_graph(data.bits)
    radii = [
        tuple(
            distance(x, y, bits)
            for x, y in zip(nominal, d.state + d.coeff + (d.C,), strict=True)
        )
        for d in boxes
    ]
    bounds = transport(
        nodes, outputs, aug, radii, bits=bits, order=order, guard_bits=guard_bits
    )
    return tuple(
        None if tube is None else widen(steps, tuple(row[: gf.N] for row in tube))
        for tube in bounds
    )


def lift_boxes(positions, velocities, masses, gravity, *, bits):
    """Interval lift including varying masses, for distance observations only."""
    from types import SimpleNamespace

    def point(z):
        if isinstance(z, I):
            return I.bounds(z.lower, z.upper, bits)
        return I.point(z, bits)

    def largest(z):
        return I(max(x.lo for x in z), max(x.hi for x in z), bits)

    def rows(data):
        if len(data) != 3 or any(len(row) != 3 for row in data):
            raise ValueError("Need three triples")
        return tuple(tuple(map(point, row)) for row in data)

    q, v = rows(positions), rows(velocities)
    m = tuple(map(point, masses))
    G = point(gravity)
    if len(m) != 3 or min(x.lo for x in (*m, G)) <= 0:
        raise ValueError("Mass and gravity must be strictly positive")
    cm = gf.multiply(
        sum(m).reciprocal(), gf.vector_sum(gf.multiply(a, t) for a, t in zip(m, v))
    )
    vc = tuple(gf.diff(t, cm) for t in v)
    p = tuple(gf.multiply(a, t) for a, t in zip(m, vc))
    edges = tuple(gf.diff(q[j], q[i]) for i, j in gf.EDGES)
    r = tuple(gf.norm2(x).sqrt() for x in edges)
    if min(z.lo for z in r) <= 0:
        raise ValueError("Unresolved initial separation")
    R = sum(r)
    a = R.sqrt()
    u = tuple(gf._lift(y, d) for y, d in zip(edges, r))
    U = tuple(gf.multiply(a.reciprocal(), z) for z in u)
    temp = gf.multiply(-1, p[0]), p[2], (point(0),) * 3
    shift = gf.multiply(
        R.reciprocal(), gf.vector_sum(gf.multiply(d, z) for d, z in zip(r, temp))
    )
    P = tuple(gf.diff(z, shift) for z in temp)
    alpha = tuple(m[i].reciprocal() + m[j].reciprocal() for i, j in gf.EDGES)
    c = tuple(G * m[i] * m[j] for i, j in gf.EDGES)
    astar, cstar = largest(alpha), largest(c)
    C = ((astar * cstar).reciprocal() * 8).sqrt()
    g = tuple(
        -(m[(i + 2) % 3].square() * alpha[j] * alpha[k]).reciprocal().sqrt()
        for i, (j, k) in enumerate(gf.OTHERS)
    )
    d = tuple((b * astar.reciprocal()).sqrt() for b in alpha)
    k = tuple(b * cstar.reciprocal() for b in c)
    E = sum(b * gf.norm2(y) / 2 for b, y in zip(m, vc)) - sum(
        b * z.reciprocal() for b, z in zip(c, r)
    )
    absE = I(
        0 if E.lo <= 0 <= E.hi else min(abs(E.lo), abs(E.hi)),
        max(abs(E.lo), abs(E.hi)),
        bits,
    )
    W = tuple(
        gf.multiply((b * cstar.reciprocal() / 2).sqrt(), gf.transpose(z, y))
        for z, y, b in zip(u, P, alpha)
    )
    h = (1 + sum(map(gf.norm2, W)) + absE * R * cstar.reciprocal()).sqrt().reciprocal()
    V = tuple(gf.multiply(h, w) for w in W)
    e = E * R * h.square() * cstar.reciprocal()
    f = absE * R * h.square() * cstar.reciprocal()
    state = gf.flatten(U) + gf.flatten(V) + (h, e, f, a, point(0))
    return SimpleNamespace(bits=bits, state=state, coeff=d + g + k, C=C)


def integrate(data, width, count, order, *, signed_order=14, block=64, guard_bits=2):
    """Prove an entire chain using signed propagation, including its defects."""
    nodes, outputs = gf.graph(data.coeff, data.C)
    return gt.integrate_graph(
        nodes,
        outputs,
        data.state,
        width,
        count,
        order,
        signed_order=signed_order,
        block=block,
        guard_bits=guard_bits,
    )

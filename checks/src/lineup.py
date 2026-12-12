"""Finite local checks for prescribed syzygy words. See exact_words_check.md.

The unverified proposal code supplies a four by two matrix for each sign
and two shooting coefficients and one time for each of six half orbits.
The proof reads them as arbitrary rationals.
"""

from __future__ import annotations

import subprocess
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cached_property
from math import ceil, isqrt

from . import global_taylor as gt
from . import pole_series as ps
from .planar_regularized import _Graph
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational

N = 13


def point_ulp(x):
    return (x.lo + x.hi) // 2


def mid(x):
    return (x.lower + x.upper) / 2


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def matvec(A, y):
    return tuple(dot(x, y) for x in A)


def inverse(rows):
    """Finite rational elimination."""
    n = len(rows)
    a = [[F(t) for t in r] + [F(i == j) for j in range(n)] for i, r in enumerate(rows)]
    for i in range(n):
        k = max(range(i, n), key=lambda j: abs(a[j][i]))
        a[i], a[k] = a[k], a[i]
        y = a[i][i]
        if not y:
            raise UnverifiedStep("Singular matrix")
        a[i] = [v / y for v in a[i]]
        for j in range(n):
            if j != i and a[j][i]:
                v = a[j][i]
                a[j] = [b - v * c for b, c in zip(a[j], a[i], strict=True)]
    return tuple(tuple(v[n:]) for v in a)


def flip(x):
    return (x[0], x[1], -x[2], -x[3])


def round_dyadic(x, bits):
    return F(round(x * (1 << bits)), 1 << bits)


def unit(j, n):
    return tuple(F(i == j) for i in range(n))


def model(masses, spin, bits=320):
    return Equations(ps.system(masses, 1, bits), _rational(spin))


@dataclass(frozen=True)
class Equations:
    data: ps.System
    spin: F

    @property
    def bits(self):
        return self.data.bits

    @property
    def k(self):
        m = self.data.masses
        w = tuple(m[i] * m[j] for i, j in [(0, 1), (0, 2), (1, 2)])
        return tuple(x / (2 * sum(w)) for x in w)

    def rhs(self, y):
        n, w = y[:3], y[3:6]
        v, a, b = y[6:9]
        D = y[9:12]
        g = tuple(
            sum(
                d * d * d * (u[j] * (-2 * c))
                for d, u, c in zip(D, self.data.beta, self.k)
            )
            for j in range(2)
        ) + (0,)
        speed = dot(w, w)
        f = dot(n, g) + speed
        dw = []
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            cross = n[j] * w[k] - n[k] * w[j]
            dw.append(g[i] - n[i] * f - v * w[i] * F(1, 2) - 2 * b * cross)
        dd = tuple(
            -d * d * d * dot(w[:2], u) * F(1, 2) for d, u in zip(D, self.data.beta)
        )
        return (
            tuple(w)
            + tuple(dw)
            + (
                (b * b - a * a) * F(1, 2) + speed * F(1, 8),
                v * a * F(1, 2),
                -v * b * F(1, 2),
            )
            + dd
            + (a * a * a,)
        )

    @cached_property
    def graph(self):
        g = _Graph(self.bits)
        y = self.rhs(tuple(g.node("input", i) for i in range(N)))
        return tuple(g.nodes), tuple(s.index for s in y)

    def initial(self, sign, z):
        """Central section of v=0. z=(n1-p1,n2-p2,w1,w2)."""
        pole = self.data.pole
        x, y = pole[0] + z[0], pole[1] + z[1]
        t = (1 - x * x - y * y).sqrt()
        u, v = z[2:]
        w = -(x * u + y * v) * t.reciprocal()
        D = tuple((1 + dot(z[:2], b)).sqrt().reciprocal() for b in self.data.beta)
        f = 2 * dot(D, self.k) - (u * u + v * v + w * w) * F(1, 4)
        beta = ((f + (f * f - 4 * self.spin**2).sqrt()) / 2).sqrt()
        b = beta * sign
        a = beta.reciprocal() * self.spin
        zero = I.point(0, self.bits)
        return (x, y, t, u, v, w, zero, a, b, *D, zero)

    def tangent(self, z):
        """Differential of initial at zero, independent of sign."""
        pole = self.data.pole
        h = pole[2].reciprocal()
        s = -dot(pole[:2], z[:2]) * h
        u = -dot(pole[:2], z[2:]) * h
        D = tuple(-dot(z[:2], b) / 2 for b in self.data.beta)
        zero = I.point(0, self.bits)
        return (*z[:2], s, *z[2:], u, zero, zero, zero, *D, zero)

    def flow(
        self,
        length,
        step,
        order,
        init,
        error=None,
        parts=1,
        guard=20,
        *,
        transport=False,
    ):
        length, step = _rational(length), _rational(step)
        n = ceil(length / step)
        h = length / n
        proof = error is not None
        nodes, out = self.graph
        opts = (
            N,
            len(nodes),
            self.bits,
            order,
            parts,
            n,
            guard,
            h.numerator,
            h.denominator,
        )
        lines = [
            " ".join(map(str, opts)),
            *gt._serialize_graph(nodes, out),
            str(len(init) - 1),
        ]
        lines.extend(" ".join(map(str, row)) for row in init)
        if proof:
            lines.append(" ".join(map(str, error)))
        mode = "lineup" if proof else "lineup_guess"
        if transport:
            if not proof:
                raise ValueError("Need a radius for signed transport")
            mode = "lineup_transport"
        p = subprocess.run(
            [gt._backend()[1], mode],
            input="\n".join(lines) + "\n",
            check=False,
            capture_output=True,
            text=True,
        )
        if p.returncode:
            raise UnverifiedStep(p.stderr.strip())
        rows = [tuple(int(x, 16) for x in row.split()) for row in p.stdout.splitlines()]
        cuts = n if proof else 0
        if len(rows) != cuts + len(init) + int(proof) or any(
            len(row) != (2 * N if k < cuts else N) for k, row in enumerate(rows)
        ):
            raise UnverifiedStep("Invalid lineup results")
        return rows[cuts : cuts + len(init)], rows[:cuts], (rows[-1] if proof else ())

    def trial(self, sign, z, cols, length, step=F(1, 4), order=21):
        init = [self.initial(sign, tuple(I.point(x, self.bits) for x in z))]
        init.extend(self.tangent(tuple(I.point(x, self.bits) for x in c)) for c in cols)
        a, _, _ = self.flow(
            length, step, order, [tuple(map(point_ulp, row)) for row in init]
        )
        return [tuple(F(x, 1 << self.bits) for x in row) for row in a]

    def bases(self, length, step=F(1, 4), order=24):
        """Shoot along the two opposite growing modes of the central orbit."""
        cs = [unit(j, 4) for j in range(4)]
        A = []
        for sign in (1, -1):
            ys = self.trial(
                sign,
                [0] * 4,
                cs if sign == 1 else list(map(flip, cs)),
                length,
                step,
                order,
            )
            A.extend(list(zip(*ys[1:]))[:2])
        U = inverse(A)
        return {
            sign: tuple(
                tuple(round_dyadic(x, self.bits) for x in (z if sign == 1 else flip(z)))
                for z in list(zip(*U))[i : i + 2]
            )
            for i, sign in [(0, 1), (2, -1)]
        }

    def nominal(self, sign, H, seed, step, order):
        """Newton proposal. The initial linearization at the pole suffices here."""
        a, b, T = seed
        z = tuple(a * x + b * y for x, y in zip(*H))
        y, u, v = self.trial(sign, z, H, T, step, order)
        w = tuple(map(mid, self.rhs(tuple(I.point(x, self.bits) for x in y))))
        f = (y[2], y[6], y[0] * y[4] - y[1] * y[3])
        deriv = [
            (p[2], p[6], p[0] * y[4] + y[0] * p[4] - p[1] * y[3] - y[1] * p[3])
            for p in (u, v, w)
        ]
        change = matvec(inverse(list(zip(*deriv))), f)
        return y, f, tuple(round_dyadic(x - d, 120) for x, d in zip(seed, change))

    def remainder(self, r):
        """Complex analytic remainder at the pole, see the launch lemma."""
        d = max(r)
        p = self.data.pole

        def one(row):
            return F(sum(ps.mag(x) for x in row), 1 << self.bits)

        if not (
            0 < self.spin <= F(1, 8)
            and d <= F(1, 1000)
            and p[2].lower >= F(9, 10)
            and one(p[:2]) <= F(1, 10)
            and max(map(one, self.data.beta)) <= 2
        ):
            raise UnverifiedStep("Outside launch lemma")
        zero = I.point(0, self.bits)
        e = I.bounds(-5 * d * d, 5 * d * d, self.bits)
        return (zero, zero, e, zero, zero, e, zero, e, e, e, e, e, zero)

    def terminal(self, center, radii, width):
        """Complex time disk at a real center, via Picard and forward AD.

        Each triple consists of an interval containing the nominal value,
        a bound on complex deviations, and a bound on the differential in
        the complex supremum norm.
        """
        nodes, out = self.graph

        def mag(x):
            return F(ps.mag(x), 1 << self.bits)

        vals = []
        for op, *args in nodes:
            if op == "input":
                i = args[0]
                y = center[i], radii[i], F(1)
            elif op == "constant":
                y = args[0], F(0), F(0)
            elif op == "scale":
                x, r, d = vals[args[0]]
                c = args[1]
                y = x * c, r * mag(c), d * mag(c)
            elif op == "add":
                y = tuple(
                    a + b for a, b in zip(vals[args[0]], vals[args[1]], strict=True)
                )
            elif op == "mul":
                x, r, d = vals[args[0]]
                z, s, f = vals[args[1]]
                y = (
                    x * z,
                    mag(x) * s + mag(z) * r + r * s,
                    (mag(x) + r) * f + (mag(z) + s) * d,
                )
            else:
                raise UnverifiedStep("Unknown terminal operation")
            vals.append(y)
        if width * max(vals[j][2] for j in out) >= 1:
            raise UnverifiedStep("No contraction in the time disk")
        return tuple(
            (mid(vals[j][0]), vals[j][1] + (vals[j][0].upper - vals[j][0].lower) / 2)
            for j in out
        )

    def launch(self, sign, H, params, width, bound):
        """Signed columns for this half and the opposite half at its minimum."""
        zero = I.point(0, self.bits)
        Z = [tuple(dot(params[:2], x) for x in zip(*H[sign]))]
        Z += [tuple(z * width for z in a) for a in H[sign]]
        Z += [tuple(z * bound for z in flip(a)) for a in H[-sign]]
        radius = [sum(map(abs, x)) for x in zip(*Z)]
        remainder = self.remainder(radius)
        W = [self.tangent(tuple(I.point(x, self.bits) for x in z)) for z in Z]
        W[0] = tuple(x + y for x, y in zip(self.initial(sign, (zero,) * 4), W[0]))
        init = [tuple(map(point_ulp, y)) for y in W]
        errors = tuple(
            sum(q.hi - point_ulp(q) for q in col) + ps.mag(e)
            for col, e in zip(zip(*W), remainder)
        )
        return init, errors

    def evaluate(self, sign, H, params, width, bound, step, order, parts=1, guard=20):
        init, err = self.launch(sign, H, params, width, bound)
        output, boxes, errors = self.flow(
            params[-1], step, order, init, err, parts, guard
        )
        rows = [tuple(F(x, 1 << self.bits) for x in row) for row in output]
        hulls = [
            tuple(I(q - r, q + r, self.bits) for q, r in zip(row[::2], row[1::2]))
            for row in boxes
        ]
        return rows, hulls, tuple(F(x, 1 << self.bits) for x in errors)


@dataclass(frozen=True)
class Letter:
    sign: int
    middle: int
    center: tuple
    section: tuple
    minimum: tuple
    max_error: F
    margin: F
    steps: int
    gap_ratio: F
    bounds: tuple
    inverse_matrix: tuple


def cover(
    s,
    sign,
    middle,
    H,
    params,
    *,
    width,
    bound,
    step=F(1, 8),
    order=48,
    parts=2,
    guard=18,
):
    """Certify every word using this letter if all neighboring letters also pass."""
    if (
        sign not in (-1, 1)
        or middle not in (1, 2, 3)
        or len(params) != 3
        or len(H) != 2
        or set(H) != {-1, 1}
    ):
        raise ValueError("Invalid half-arc")
    width, bound, step = map(_rational, (width, bound, step))
    params = tuple(map(_rational, params))
    if not (
        min(width, bound, step, s.spin) > 0
        and max(abs(x) for x in params[:2]) + width < bound
        and params[-1] > width
    ):
        raise ValueError("Invalid parameter ranges")
    if not all(len(v) == 2 and all(len(r) == 4 for r in v) for v in H.values()):
        raise ValueError("Invalid launch matrices")
    H = {sig: tuple(tuple(map(_rational, r)) for r in v) for sig, v in H.items()}
    bits = s.bits

    def pt(x):
        return I.point(x, bits)

    def pm(x):
        return I.bounds(-x, x, bits)

    inverse((*H[sign], *map(flip, H[-sign])))
    rows, hulls, E = s.evaluate(
        sign, H, params, width, bound, step, order, parts, guard
    )
    C, X, Y, U, V = rows
    center = tuple(map(pt, C))
    pad = F(32) * width
    radii = tuple(
        pad + abs(x) + abs(y) + abs(u) + abs(v) + q
        for x, y, u, v, q in zip(X, Y, U, V, E, strict=True)
    )
    deriv = s.terminal(center, radii, width)
    if any((abs(c) + r) * width >= pad for c, r in deriv):
        raise UnverifiedStep("Unable to bracket both time shifts")
    tube = tuple(pt(c) + pm(r) for c, r in zip(C, radii, strict=True))
    T = tuple(c * width for c, _ in deriv)

    def mag(x):
        return F(ps.mag(x), 1 << bits)

    remainder = tuple(
        abs(u) + abs(v) + e + r * width
        for u, v, e, (_, r) in zip(U, V, E, deriv, strict=True)
    )
    # Signs on each leg from the central section to the alignment.
    if not (all(h[2].lo > 0 or h[5].hi < 0 for h in hulls) and tube[5].hi < 0):
        raise UnverifiedStep("Extra alignment not excluded")
    if not all(h[1].bits == bits for h in hulls):
        raise UnverifiedStep("Incorrect scale")
    h0 = tuple(list(hulls) + [tube])
    # A small-radius minimum cannot recur within a leg. Check v or
    # its derivative until the final segment with a > 1/10.
    small = [i for i, h in enumerate(h0) if h[7].lower <= F(1, 10)]
    if (
        not small
        or small[-1] >= len(hulls)
        or any(h[6].lo <= 0 and s.rhs(h)[6].lo <= 0 for h in h0[: small[-1] + 1])
    ):
        raise UnverifiedStep("Small-radius minimum not isolated")
    G = max(h[i].upper for h in h0 for i in range(9, 12))
    if G <= 0 or min(h[i].lower for h in h0 for i in range(9, 12)) <= 0:
        raise UnverifiedStep("Nonpositive reciprocal gap")
    # Affirm radius bounds by a direct check of scaled a, b, a*b=spin,
    # and the hemisphere chosen in the physical lift.
    if not (max(h[7].upper for h in h0) < 2 and max(mag(h[8]) for h in h0) < 2):
        raise UnverifiedStep("Size test failed")
    if not all(h[2].lower > 0 for h in hulls[:1]):
        raise UnverifiedStep("Wrong initial hemisphere")
    # At the section choose linear projection onto a tangent to n1,n2.
    if not (tube[0] * C[0] + tube[1] * C[1]).lo > 0:
        raise UnverifiedStep("Equator projection not injective")
    pair = 3 - middle
    if not all(tube[9 + pair].upper < tube[9 + i].lower for i in range(3) if i != pair):
        raise UnverifiedStep("Incorrect middle body")

    def values(y):
        return (y[2], y[7], C[0] * y[1] - C[1] * y[0], y[6], y[0] * y[4] - y[1] * y[3])

    def direction(a):
        return (
            a[2],
            a[7],
            C[0] * a[1] - C[1] * a[0],
            a[6],
            C[0] * a[4] + C[4] * a[0] - C[1] * a[3] - C[3] * a[1],
        )

    def combine(x, y):
        return (x[0], y[0], x[1] - y[1], x[2] - y[2], x[3] + y[3], x[4] + y[4])

    b = combine(values(C), values(C))
    Z = (F(0),) * 5
    jac = [direction(x) for x in (X, Y, T)]
    A = list(zip(*([combine(z, Z) for z in jac] + [combine(Z, z) for z in jac])))
    B = inverse(A)
    # Nonlinear remainder of the equator momentum n1*w2 - n2*w1.
    e = list(direction(remainder))
    e[2] = abs(C[0]) * remainder[1] + abs(C[1]) * remainder[0]
    a = tuple(
        abs(x) + abs(y) + abs(t) + q
        for x, y, t, q in zip(X, Y, T, remainder, strict=True)
    )
    e[4] = (
        sum(abs(C[i]) * remainder[j] for i, j in [(0, 4), (4, 0), (1, 3), (3, 1)])
        + a[0] * a[4]
        + a[1] * a[3]
    )
    total = (e[0], e[0], *(2 * x for x in e[1:]))
    fraction = max(abs(dot(w, b)) + dot(tuple(map(abs, w)), total) for w in B)
    if fraction >= F(1, 4):
        raise UnverifiedStep(f"Insufficient contraction margin: {float(fraction)}")
    z = tuple(
        pm(bound * sum(abs(x) for sig in (-1, 1) for x in [H[sig][0][i], H[sig][1][i]]))
        for i in range(4)
    )
    at_turn = s.initial(sign, z)
    # The linear variation of b is zero. Keep that cancellation in
    # the bounds on the very small physical radius, too.
    b0 = s.initial(sign, (pt(0),) * 4)[8]
    beta = b0 + s.remainder(tuple(map(mag, z)))[8]
    at_turn = (*at_turn[:7], beta.reciprocal() * sign * s.spin, beta, *at_turn[9:])
    if s.rhs(at_turn)[6].lo <= 0:
        raise UnverifiedStep("No local minimum")
    return Letter(
        sign,
        middle,
        params,
        tube,
        at_turn,
        max(E),
        1 - fraction,
        len(hulls),
        1 / G,
        (a, e, total),
        B,
    )


def example(which, bits=320):
    """All dimensional constants of the two certified models are rational."""
    if which == "equal":
        m, j, gravity, width = (1, 1, 1), F(1, 1 << 56), F(1, 6), F(1, 10**7)
    elif which == "unequal":
        m = tuple(F(75 * k, 1874) for k in (24, 25, 26))
        j, gravity, width = F(1, 1 << 64), F(937, 5625), F(1, 10**8)
    else:
        raise ValueError("Expected equal or unequal")
    M = sum(m)
    W = sum(m[i] * m[k] for i, k in ((0, 1), (0, 2), (1, 2)))
    if M != W or 2 * gravity * W != 1:
        raise ArithmeticError("Wrong normalization")
    return model(m, j, bits), gravity, width


def propose(which):
    """Untrusted shooting on an equilateral ellipse with two free modes."""
    eq = which == "equal"
    s, _, _ = example(which, 256 if eq else 320)
    n = 56 if eq else 64
    length = round_dyadic(F("1.38629436111989061883446424") * (n + 2), 88)
    H = s.bases(length, F(1, 3), 21)
    out = {"H": H}
    for sign in (1, -1):
        for i, xy in enumerate([("2.51", 0), ("-1.255", "2.17"), ("-1.255", "-2.17")]):
            seed = (F(xy[0]), F(xy[1]), length + F(".107"))
            for _ in range(9):
                _, f, seed = s.nominal(sign, H[sign], seed, F(1, 4), 18)
                if max(map(abs, f)) < F(1, 10**15):
                    break
            out[str(sign * (3 - i))] = seed
    return out


def centers(raw):
    """Read exact rational data from an untrusted JSON object."""

    def rationals(v):
        if not isinstance(v, list) or not all(isinstance(x, str) for x in v):
            raise ValueError("Need a list of rational strings")
        return tuple(map(F, v))

    H = {k: tuple(rationals(row) for row in raw["H"][str(k)]) for k in (-1, 1)}
    params = {i: rationals(raw[str(i)]) for i in (-3, -2, -1, 1, 2, 3)}
    return H, params


OFFSET = F(1, 10**9)


def triangle(s):
    """One rational placement close to a small-radius turning point."""
    L = s.spin**2 * (1 + OFFSET**2 / 4)
    h = F(isqrt(3 * 10**80), 2 * 10**40)
    return ((F(0), F(0)), (L, F(0)), (L * (F(1, 2) + F(1, 10**30)), L * h))


def targets(s, q):
    """The normalized first two shape coordinates and b of this placement."""
    m = s.data.masses

    def root(t):
        return I.point(t, s.bits).sqrt()

    # Work in units j^2 to keep the squared radius close to one.
    q = tuple(tuple(t / s.spin**2 for t in row) for row in q)
    X = tuple(root(s.data.mu) * (y - x) for x, y in zip(q[0], q[1], strict=True))
    Y = tuple(
        root(s.data.nu) * (z - (x * m[0] + y * m[1]) / (m[0] + m[1]))
        for x, y, z in zip(*q)
    )
    u, v = dot(X, X), dot(Y, Y)
    r = (u + v).reciprocal()
    return ((u - v) * r, 2 * dot(X, Y) * r), r.sqrt().sqrt()


def placement_checks(s, H, params, width, q):
    """Strict inequalities for the common-placement lemma."""

    def mag(x):
        return F(ps.mag(x), 1 << s.bits)

    if s.spin > F(1, 1 << 56) or not 0 < width <= F(1, 10**7):
        raise UnverifiedStep("Wrong placement scale")
    d = max(4 * sum(abs(col[i]) for col in (*H[1], *H[-1])) for i in range(4))
    if d > F(2, 10**21):
        raise UnverifiedStep("Large launch column")
    s.remainder((d,) * 4)
    if q[0] != (0, 0) or q[1][0] <= 0 or q[1][1] != 0 or q[2][1] <= 0:
        raise UnverifiedStep("Wrong axes")
    lengths = [
        sum((a - b) ** 2 for a, b in zip(q[i], q[j], strict=True))
        for i, j in ((0, 1), (0, 2), (1, 2))
    ]
    if len(set(lengths)) != 3:
        raise UnverifiedStep("Scalene test failed")
    target, b = targets(s, q)
    z = I.point(0, s.bits)
    b0 = s.initial(1, (z,) * 4)[8]
    if mag(b - b0 + OFFSET**2 / 8) >= OFFSET**2 * F(1, 10**8):
        raise UnverifiedStep("Wrong radius")
    diff = tuple(x - y for x, y in zip(target, s.data.pole[:2], strict=True))
    L = list(zip(*H[1]))[:2]
    M = inverse(list(zip(*H[-1]))[:2])
    norm = max(sum(map(abs, r)) for r in M)
    if norm > 5 * 10**25:
        raise UnverifiedStep("Poor launch inverse")
    bound = F(0)
    for i in (1, 2, 3):
        p = tuple(I.bounds(x - width, x + width, s.bits) for x in params[i][:2])
        xi = matvec(M, tuple(t - u for t, u in zip(diff, matvec(L, p), strict=True)))
        bound = max(bound, *map(mag, xi))
    if bound >= F(29, 10):
        raise UnverifiedStep("Launch leaves the disk")
    return d, norm, bound

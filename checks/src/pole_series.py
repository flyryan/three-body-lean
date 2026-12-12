"""A certified analytic chart of ejections near an equilateral shape.

Independent variable log r, r the mass radius. The chart uses two growing
angular amplitudes and the scaled energy. Interval linear solves give the
finite coefficients. A complex residual bound encloses the infinite tail and
the derivatives of the two angular amplitudes.
"""

from __future__ import annotations

import subprocess
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache

from . import global_taylor as gt
from .planar_regularized import _Graph
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational

N = 12


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def square(x):
    return x.square() if isinstance(x, I) else x * x


def norm(x):
    return sum(map(square, x))


def mag(x):
    return max(-x.lo, x.hi)


def abs_upper(x):
    return F(mag(x), 1 << x.bits)


def mid(x):
    return (x.lower + x.upper) / 2


def pointwise(x, y):
    return tuple(a * b for a, b in zip(x, y, strict=True))


@dataclass(frozen=True)
class System:
    masses: tuple
    gravity: F
    mu: F
    nu: F
    beta: tuple
    c: tuple
    pole: tuple
    kappa: I

    @property
    def bits(self):
        return self.kappa.bits

    def field(self, state):
        S = state[:3]
        W = state[3:6]
        u = state[6]
        d = state[7:10]
        k, t = state[10:12]
        speed = norm(W)
        cubes = tuple(square(z) * z for z in d)
        g = tuple(
            sum(cubes[i] * (-self.c[i] * self.beta[i][j] * 2) for i in range(3))
            for j in range(2)
        )
        factor = dot(S[:2], g) + speed
        dS = tuple(w * u for w in W)
        dW = tuple(
            ((g[j] if j < 2 else 0) - factor * S[j]) * u - W[j] * F(1, 2)
            for j in range(3)
        )
        du = -(square(u) * u) * (speed * F(1, 8) + k)
        dd = tuple(
            dot(dS[:2], b) * z * F(-1, 2) for b, z in zip(self.beta, cubes, strict=True)
        )
        return dS + dW + (du,) + dd + (k, u - t * F(3, 2))

    @lru_cache(maxsize=8)
    def graph(self):
        g = _Graph(self.bits)
        x = tuple(g.node("input", j) for j in range(N))
        out = self.field(x)
        return tuple(g.nodes), tuple(w.index for w in out)


def system(masses, gravity=1, bits=384):
    m = tuple(map(_rational, masses))
    G = _rational(gravity)
    if len(m) != 3 or min(*m, G) <= 0:
        raise ValueError("Three positive masses and positive gravity required")
    w = (m[0] * m[1], m[0] * m[2], m[1] * m[2])
    M = sum(m)
    mu = m[0] * m[1] / (m[0] + m[1])
    nu = m[2] * (m[0] + m[1]) / M
    p = m[1] / (m[0] + m[1])
    l2 = M / sum(w)
    A = I.point(1 / mu, bits).sqrt()
    B = I.point(1 / nu, bits).sqrt()
    beta = tuple(
        ((a.square() - b.square()) / (2 * l2), a * b / l2)
        for a, b in ((A, I.point(0, bits)), (A * p, B), (A * (p - 1), B))
    )
    c = tuple(I.point(1 / l2, bits).sqrt() * G * z for z in w)
    x0 = I.point(2 * mu * l2 - 1, bits)
    x1 = I.point(mu * nu, bits).sqrt() * (2 * l2) * (F(1, 2) - p)
    a = (1 - x0.square() - x1.square()).sqrt()
    if a.lo <= 0:
        raise UnverifiedStep("Pole chart unresolved")
    return System(m, G, mu, nu, beta, c, (x0, x1, a), sum(c))


def first_modes(d):
    """Eigenvectors of the true angular linearization, without a root finder."""
    zero = I.point(0, d.bits)
    one = I.point(1, d.bits)
    p = d.pole[:2]
    u = (2 * d.kappa).sqrt().reciprocal()
    H = tuple(
        tuple(
            sum(c * b[i] * b[j] for c, b in zip(d.c, d.beta)) * F(3, 4)
            for j in range(2)
        )
        for i in range(2)
    )
    a, b, c, h = tuple(
        4 * u.square() * (H[i][j] - p[i] * (p[0] * H[0][j] + p[1] * H[1][j]))
        for i in range(2)
        for j in range(2)
    )
    if len(set(d.masses)) == 1:
        # The exact matrix is a positive scalar by cyclic symmetry.
        spectrum = ((a, (one, zero)), (a, (zero, one)))
    else:
        disc = (a - h).square() + 4 * b * c
        if disc.lo <= 0:
            raise UnverifiedStep("Angular eigenvalues not separated")
        s = disc.sqrt()
        pair = []
        for v in ((a + h - s) / 2, (a + h + s) / 2):
            candidates = ((b, v - a), (v - h, c))
            vec = max(candidates, key=lambda t: norm(t).lo)
            j = max(range(2), key=lambda j: mag(vec[j]))
            inv = vec[j].reciprocal()
            pair.append(
                (v, tuple(one if i == j else x * inv for i, x in enumerate(vec)))
            )
        spectrum = tuple(pair)
    eig = []
    initial = [d.pole + (zero, zero, zero, u, one, one, one, zero, 2 * u / 3)]
    for v, e in spectrum:
        lam = (v + F(1, 16)).sqrt() - F(1, 4)
        eig.append(lam)
        S = e + (-dot(p, e) * d.pole[2].reciprocal(),)
        W = tuple(s * lam * u.reciprocal() for s in S)
        D = tuple(-dot(row, e) / 2 for row in d.beta)
        initial.append(S + W + (zero,) + D + (zero, zero))
    eig.append(one)
    du = -u * u * u
    initial.append((zero,) * 6 + (du, zero, zero, zero, one, du * F(2, 5)))
    if min(v.lo for v in eig) <= 0:
        raise UnverifiedStep("Nonpositive growth rate")
    return tuple(eig), tuple(initial)


def indices(order):
    return tuple(
        (a, b, n - a - b)
        for n in range(order + 1)
        for a in range(n + 1)
        for b in range(n - a + 1)
    )


def coefficients(d, order, rates, start):
    nodes, out = d.graph()
    options = (N, len(nodes), d.bits, order, 1, 1, 0, 1, 1)
    lines = [" ".join(map(str, options)), *gt._serialize_graph(nodes, out)]
    for row in (rates, *start):
        lines.extend(f"{x.lo} {x.hi}" for x in row)
    _, exe = gt._backend()
    run = subprocess.run(
        [str(exe), "pole"],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
    )
    if run.returncode:
        raise UnverifiedStep(run.stderr.strip() or "Pole coefficients failed")
    ans = [start[0]]
    for line in run.stdout.splitlines():
        row = [int(x, 16) for x in line.split()]
        if len(row) != 2 * N:
            raise RuntimeError("Truncated coefficient")
        ans.append(tuple(I(row[2 * j], row[2 * j + 1], d.bits) for j in range(N)))
    if len(ans) != len(indices(order)):
        raise RuntimeError("Wrong number of coefficients")
    return tuple(ans)


def majorant(d, origin, radii):
    """Complex values and induced infinity norms about the exact origin.

    Each node uses the interval constant, an absolute perturbation bound,
    and an l1 derivative bound on the product of disks.
    """
    nodes, out = d.graph()
    a = []
    for op, *args in nodes:
        if op == "input":
            j = args[0]
            z, r, L = origin[j], radii[j], F(1)
        elif op == "constant":
            z, r, L = args[0], F(0), F(0)
        elif op == "scale":
            j, c = args
            p, q, h = a[j]
            z, r, L = p * c, q * abs_upper(c), h * abs_upper(c)
        else:
            i, j = args
            p, q, h = a[i]
            v, w, g = a[j]
            if op == "add":
                z, r, L = p + v, q + w, h + g
            elif op == "mul":
                z = p * v
                r = abs_upper(p) * w + abs_upper(v) * q + q * w
                L = h * (abs_upper(v) + w) + g * (abs_upper(p) + q)
            else:
                raise ValueError("Unsupported graph node")
        a.append((z, r, L))
    return max(abs_upper(a[i][0]) + a[i][1] for i in out), max(a[i][2] for i in out)


@dataclass(frozen=True)
class Chart:
    system: System
    order: int
    rates: tuple
    powers: tuple
    coeff: tuple
    radius: F
    field_bound: F
    lip: F
    decay: F
    small: F

    def tail(self, domain):
        e = _rational(domain)
        if not 0 < e < self.radius:
            raise ValueError("Seed domain outside the comparison disk")
        q = e / self.radius
        err = (
            self.field_bound
            * q ** (self.order + 1)
            / ((1 - q) * (self.decay - self.lip))
        )
        if max(self.variation(e)) + err >= self.small:
            raise UnverifiedStep("Seed outside the verified contraction neighborhood")
        return err

    def variation(self, r):
        return _variation(self.powers, self.coeff, r)

    def evaluate(self, z, domain, *, derivatives=True):
        """Enclose the real graph, optionally with both angular derivatives."""
        if len(z) != 3:
            raise ValueError("Need two angular amplitudes and a scaled energy")
        bits = self.system.bits
        x = tuple(v if isinstance(v, I) else I.point(v, bits) for v in z)
        radii = tuple(domain - abs_upper(v) for v in x)
        if min(radii) <= 0:
            raise ValueError("No Cauchy margin")
        err = self.tail(domain)
        p = [[I.point(1, bits), t] for t in x]
        for r in p:
            for k in range(2, self.order + 1):
                r.append(r[-1] * r[1])
        count = 3 if derivatives else 1
        out = [[I.point(0, bits)] * N for _ in range(count)]
        for v, co in zip(self.powers, self.coeff, strict=True):
            for j in range(count):
                if j > 0 and not v[j - 1]:
                    continue
                d = p[0][v[0] - (j == 1)] * p[1][v[1] - (j == 2)] * p[2][v[2]]
                if j:
                    d = d * v[j - 1]
                for k, c in enumerate(co):
                    out[j][k] += d * c
        result = []
        for j, row in enumerate(out):
            b = err / radii[j - 1] if j else err
            extra = I.bounds(-b, b, bits)
            result.append(tuple(y + extra for y in row))
        # Exact identity for the skew product k_x=k.
        result[0] = result[0][:10] + (x[2],) + result[0][11:]
        for j in range(1, count):
            result[j] = result[j][:10] + (I.point(0, bits),) + result[j][11:]
        return tuple(result)


def _variation(idx, coeff, r):
    r = _rational(r)
    bits = coeff[0][0].bits
    n = sum(idx[-1])
    sums = [[0] * N for _ in range(n + 1)]
    for v, row in zip(idx[1:], coeff[1:], strict=True):
        for j, c in enumerate(row):
            sums[sum(v)][j] += mag(c)
    return tuple(
        sum(F(sums[k][j], 1 << bits) * r**k for k in range(1, n + 1)) for j in range(N)
    )


def chart(d, order, *, radius=F(1, 32), small=F(1, 1000)):
    if type(order) is not int or not 2 <= order <= 48:
        raise ValueError("Invalid order")
    radius, small = map(_rational, (radius, small))
    if not radius > small > 0:
        raise ValueError("Invalid domains")
    rates, start = first_modes(d)
    if (
        min(x.lower for x in (start[0][2], start[0][6], *start[0][7:10], start[0][11]))
        <= small
    ):
        raise UnverifiedStep(
            "Pole, reciprocal gaps or clock not positive on the small disk"
        )
    idx = indices(order)
    coeff = coefficients(d, order, rates, start)
    B, _ = majorant(d, start[0], _variation(idx, coeff, radius))
    _, lip = majorant(d, start[0], (small,) * N)
    # Keep constants short and outward.
    B = I.point(B, 48).upper
    lip = I.point(lip, 48).upper
    decay = (order + 1) * min(x.lower for x in rates)
    if decay <= max(1, lip):
        raise UnverifiedStep(
            "The pole decay rate does not dominate the Lipschitz bound"
        )
    return Chart(d, order, rates, idx, coeff, radius, B, lip, decay, small)

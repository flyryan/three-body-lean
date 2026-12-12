"""Exact primal-dual checker for direct Newtonian total-collision velocities.

Works on the full positive definite cone of two-edge Gram matrices. A
polynomial proposal is an untrusted test function, not a numerical orbit.
All inequalities are recomputed with integer/rational arithmetic.
See docs/drafts/collapse_action.md for the action, endpoint and error proofs.
"""

from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as F
from math import gcd, isqrt, lcm

from .validated_three_body import Interval as I, UnverifiedStep, _rational


def check_gram(gram):
    a, b, d = map(_rational, gram)
    if not (a > 0 and a * d > b * b):
        raise ValueError(
            "Direct spatial classification requires a noncollinear triangle"
        )
    return a, b, d


def spatial_gram(positions):
    if len(positions) != 3 or any(len(x) != 3 for x in positions):
        raise ValueError("Three spatial positions expected")
    q, u, v = [tuple(map(_rational, x)) for x in positions]
    x, y = tuple(a - b for a, b in zip(u, q)), tuple(a - b for a, b in zip(v, q))

    def dot(a, b):
        return sum(z * w for z, w in zip(a, b))

    return check_gram((dot(x, x), dot(x, y), dot(y, y)))


def dynamics(masses, gravity):
    a, b, c = map(_rational, masses)
    G = _rational(gravity)
    if min(a, b, c, G) <= 0:
        raise ValueError("Positive masses and G required")
    M = a + b + c
    B = (b * (a + c) / M, -b * c / M, c * (a + b) / M)
    C = (1 / a + 1 / b, 1 / a, 1 / a + 1 / c)
    return B, C, (G * a * b, G * a * c, G * b * c)


@dataclass(frozen=True)
class Piece:
    width: F | None
    coefficients: tuple


class _Polynomial:
    """Integer numerator coefficients in increasing degree, one denominator."""

    __slots__ = ("a", "d")

    def __init__(self, a, d=1):
        h = gcd(d, *a)
        self.a = tuple(v // h for v in a)
        self.d = d // h

    @staticmethod
    def from_fractions(values):
        xs = tuple(map(_rational, values))
        d = lcm(*(v.denominator for v in xs))
        return _Polynomial(tuple(v.numerator * (d // v.denominator) for v in xs), d)

    def __neg__(self):
        return _Polynomial(tuple(-v for v in self.a), self.d)

    def __add__(self, other):
        if not isinstance(other, _Polynomial):
            other = _Polynomial.from_fractions((other,))
        d = lcm(self.d, other.d)
        n = max(len(self.a), len(other.a))
        c = [0] * n
        for row in (self, other):
            k = d // row.d
            for i, v in enumerate(row.a):
                c[i] += k * v
        return _Polynomial(c, d)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, _Polynomial):
            p = _rational(other)
            return _Polynomial(
                tuple(v * p.numerator for v in self.a), self.d * p.denominator
            )
        c = [0] * (len(self.a) + len(other.a) - 1)
        for i, v in enumerate(self.a):
            if v:
                for j, w in enumerate(other.a):
                    c[i + j] += v * w
        return _Polynomial(c, self.d * other.d)

    __rmul__ = __mul__

    def derivative(self, dx):
        if dx is None or len(self.a) == 1:
            return _Polynomial((0,))
        return _Polynomial(
            tuple(i * self.a[i] for i in range(1, len(self.a))), self.d
        ) * (2 / dx)

    @property
    def norm(self):
        return F(sum(map(abs, self.a)), self.d)

    @property
    def lower(self):
        return F(self.a[0] - sum(map(abs, self.a[1:])), self.d)


def _ceil(x, bits):
    y = x * (1 << bits)
    return F(-((-y.numerator) // y.denominator), 1 << bits)


def _sqrt_lower(x, bits):
    if x <= 0:
        raise UnverifiedStep("No positive square root lower bound")
    return F(isqrt((x.numerator << (2 * bits)) // x.denominator), 1 << bits)


@dataclass(frozen=True)
class Certificate:
    gram: tuple
    masses: tuple
    gravity: F
    start: F
    stop: F
    center: tuple
    radius: F
    constant: F
    quadratic: F
    perturbation: F
    cells: int
    bits: int

    @property
    def scaled(self):
        return tuple(
            I.bounds(x - self.radius, x + self.radius, self.bits) for x in self.center
        )

    @property
    def duration(self):
        return I.bounds(self.start, self.stop, self.bits)

    def energy(self):
        """Enclose the energy of the exact direct branch for all covered times."""
        x, y, z = self.gram
        _, (a, b, d), c = dynamics(self.masses, self.gravity)
        p, q, r = self.scaled
        A, B, C, D = a * p + b * q, a * q + b * r, b * p + d * q, b * q + d * r
        twice_kinetic = (
            x * (p * A + q * C) + 2 * y * (p * B + q * D) + z * (q * B + r * D)
        ) * self.duration.square().reciprocal()
        potential = sum(
            s * I.point(l, self.bits).sqrt().reciprocal()
            for s, l in zip(c, (x, z, x + z - 2 * y))
        )
        return twice_kinetic / 2 - potential

    def velocities(self, positions, drift=(0, 0, 0)):
        """Enclose the incoming Cartesian velocities at the supplied positions."""
        if spatial_gram(positions) != self.gram:
            raise ValueError("Gram mismatch")
        _, (a, b, d), _ = dynamics(self.masses, self.gravity)
        i, j, k = self.scaled
        s, t, u, v = i * a + j * b, i * b + j * d, j * a + k * b, j * b + k * d
        m, n, l = self.masses
        if len(drift) != 3:
            raise ValueError("Three center velocity components required")
        inv = self.duration.reciprocal()

        def axis(x, y, z, w):
            vx = -((y - x) * s + (z - x) * u) * inv
            vy = -((y - x) * t + (z - x) * v) * inv
            v0 = _rational(w) - (n * vx + l * vy) / (m + n + l)
            return v0, v0 + vx, v0 + vy

        return tuple(zip(*(axis(*q) for q in zip(*positions, drift, strict=True))))


def _local(coeff, dx, C, c, start, stop, support, bits):
    x, y, z, p, q, r = (_Polynomial.from_fractions(row) for row in coeff)
    xx, yy, zz, pp, qq, rr = (s.derivative(dx) for s in (x, y, z, p, q, r))
    a, b, d = C
    A, B, D, E = a * p + b * q, a * q + b * r, b * p + d * q, b * q + d * r
    # W=C R. Defect of H'=4H/3-W H-H W^T.
    xx = xx - F(4, 3) * x + 2 * (A * x + B * y)
    yy = yy - F(4, 3) * y + (A + E) * y + B * z + D * x
    zz = zz - F(4, 3) * z + 2 * (D * y + E * z)
    # R+R'-R C R = sum beta_i ell_i ell_i^T.
    l = p + pp - p * A - q * D
    m = q + qq - p * B - q * E
    n = r + rr - q * B - r * E
    beta = (l + m, n + m, -m)
    lower = (x * z - y * y).lower
    if min(x.lower, lower) <= 0:
        raise UnverifiedStep("Subdivide to prove positive definiteness")
    lh = lower / (x + z).norm
    lc = (a * d - b * b) / (a + d)
    # Support of endpoint variations H -> H + delta (1-x)_+ D, ||D||_F <= 1.
    # Lower bounds use half the available margin even on the unperturbed tail.
    cap = lh / 2
    base = (xx.norm**2 + 2 * yy.norm**2 + zz.norm**2) / (2 * lh * lc)
    variation = (
        (F(7, 3) + 2 * (A.norm + B.norm + D.norm + E.norm)) ** 2 / (2 * lh * lc)
        if support
        else F(0)
    )
    for ell, weight, charge in zip((x, z, x + z - 2 * y), beta, c):
        dmin = ell.lower
        if min(dmin, weight.lower) <= 0:
            raise UnverifiedStep("Positive edge and dual weights unresolved")
        cap = min(cap, dmin / 4)
        floor = _sqrt_lower(dmin / 2, bits)
        if floor <= 0:
            raise UnverifiedStep("Increase checker precision")
        lower_q = (start**2 * charge) ** 2
        upper_q = (stop**2 * charge) ** 2
        square = weight * weight * ell * ell * ell
        error = (
            (square - (upper_q + lower_q) / 2).norm + (upper_q - lower_q) / 2
        ) / lower_q
        factor = 2 * stop**2 * charge / floor
        base += factor * error**2
        if support:
            variation += factor * (10 * (1 + error) / dmin) ** 2
    return _ceil(base, bits), _ceil(variation, bits), cap


def certify(pieces, gram, masses, gravity, duration, *, until=None, bits=256):
    """Prove the incoming velocity for each physical duration in [duration,until].

    The proposal may be inaccurate. Only rational bounds on the polynomial
    defects and continuity at all joins are used. A loose bound is still valid.
    """
    gram = check_gram(gram)
    masses = tuple(map(_rational, masses))
    gravity = _rational(gravity)
    _, C, c = dynamics(masses, gravity)
    start = _rational(duration)
    stop = start if until is None else _rational(until)
    if start <= 0 or stop < start or type(bits) is not int or bits < 32:
        raise ValueError("Invalid time interval or precision")
    if len(pieces) < 2 or pieces[-1].width is not None:
        raise ValueError("A constant infinite tail after the finite cells is required")
    time = P = Q = F(0)
    cap = prev = None
    for index, piece in enumerate(pieces):
        row = piece.coefficients
        if len(row) != 6 or any(not col for col in row):
            raise ValueError("Need six nonempty polynomials")
        dx = piece.width
        if index == len(pieces) - 1:
            if any(len(col) != 1 for col in row):
                raise ValueError("Tail must be constant")
            if time < 1:
                raise ValueError("Finite pieces must cover at least one unit")
        elif dx is None or _rational(dx) <= 0:
            raise ValueError("Nonpositive cell width")
        else:
            dx = _rational(dx)
        left = tuple(sum(x[::2]) - sum(x[1::2]) for x in row)
        if index == 0:
            if left[:3] != gram:
                raise ValueError("Wrong initial Gram matrix")
            center = tuple(map(_rational, left[3:]))
        elif left != prev:
            raise ValueError("Discontinuous test function")
        prev = tuple(map(sum, row))
        p, q, r = _local(row, dx, C, c, start, stop, time < 1, bits)
        # exp(-x/3) <= 2^-floor(10*x/21), since exp(7/10) > 2.
        weight = (dx if dx is not None else F(3)) / (1 << ((10 * time) // 21))
        P += _ceil(weight * p, bits)
        Q += _ceil(weight * q, bits)
        if time < 1:
            cap = r if cap is None else min(r, cap)
        if dx is not None:
            time += dx
    delta = min(cap, _sqrt_lower(P / Q, bits) if P else cap)
    if delta <= 0:
        raise UnverifiedStep("Increase checker precision")
    radius = _ceil(2 * (P / delta + Q * delta), bits) if P else F(0)
    return Certificate(
        gram,
        masses,
        gravity,
        start,
        stop,
        center,
        radius,
        P,
        Q,
        delta,
        len(pieces) - 1,
        bits,
    )

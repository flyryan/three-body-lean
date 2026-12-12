"""A certified jump over many perturbed KS cycles in a distant triple.

The input scale is G*(m1+m2)=2, inner energy -2*mu, exterior offset
Y/d with |Y|=1.  A rational Fourier-polynomial calculation is followed by
ball evaluation at any requested phase.  See docs/drafts/cycle_jump.md.
"""

from dataclasses import dataclass, field
from functools import lru_cache

from flint import arb, ctx, fmpq, fmpq_mpoly_ctx


def L(u):
    a, b, c, d = u
    return (c, d, a, b), (-d, c, b, -a), (a, b, -c, -d)


# Real trigonometric algebra A(cos(t),t)+sin(t)*B(cos(t),t).
_RING = fmpq_mpoly_ctx.get(("x", "t"))
_X, _T = _RING.gens()
_NIL = _RING.constant(0)
_ID = _RING.constant(1)


def rational(q):
    if isinstance(q, float):
        raise TypeError("Use rational initial data")
    return fmpq(int(q.numerator), int(q.denominator))


@dataclass(frozen=True)
class Harmonic:
    a: object
    b: object = field(default_factory=lambda: _RING.constant(0))

    def __add__(self, other):
        return Harmonic(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        return Harmonic(self.a - other.a, self.b - other.b)

    def __mul__(self, other):
        if isinstance(other, Harmonic):
            return Harmonic(
                self.a * other.a + (1 - _X**2) * (self.b * other.b),
                self.b * other.a + self.a * other.b,
            )
        return Harmonic(self.a * other, self.b * other)

    def integral(self):
        # Primitive with value zero at t=0.
        return sum(
            (
                _primitive(i, int(m), int(k)) * coefficient
                for i, q in enumerate((self.a, self.b))
                for (m, k), coefficient in q.terms()
            ),
            _ZERO,
        )

    def derivative(self):
        return Harmonic(
            self.a.derivative(1) + _X * self.b - (1 - _X**2) * self.b.derivative(0),
            self.b.derivative(1) - self.a.derivative(0),
        )


_ZERO = Harmonic(_NIL)
_ONE = Harmonic(_ID)
_C = Harmonic(_X)
_S = Harmonic(_NIL, _ID)


@lru_cache(None)
def _primitive(i, m, k):
    if i:
        out = Harmonic(-(_T**k) * _X ** (m + 1) + int(k == 0))
        if k:
            out = out + _primitive(0, m + 1, k - 1) * k
        return out * fmpq(1, m + 1)
    if m == 0:
        return Harmonic(_T ** (k + 1) * fmpq(1, k + 1))
    out = Harmonic(_NIL, _T**k * _X ** (m - 1))
    if m > 1:
        out = out + _primitive(0, m - 2, k) * (m - 1)
    if k:
        out = out - _primitive(1, m - 1, k - 1) * k
    return out * fmpq(1, m)


class Jet:
    """Lazy series in d. Inputs are filled causally in increasing degree."""

    def __init__(self, rule):
        self.rule = rule
        self.rows = []

    def __getitem__(self, k):
        if k < 0:
            return _ZERO
        while len(self.rows) <= k:
            self.rows.append(self.rule(len(self.rows)))
        return self.rows[k]

    def __add__(self, other):
        return Jet(lambda k: self[k] + other[k])

    def __sub__(self, other):
        return Jet(lambda k: self[k] - other[k])

    def __neg__(self):
        return self * -1

    def __mul__(self, other):
        if not isinstance(other, Jet):
            return Jet(lambda k: self[k] * other)
        return Jet(lambda k: sum((self[i] * other[k - i] for i in range(k + 1)), _ZERO))

    def shift(self, n):
        return Jet(lambda k: self[k - n])

    def inverse_cube(self):
        # R(0)=1. 2R h' + 3R' h = 0 for h=R^(-3/2).
        def rule(k):
            if k == 0:
                if self[0] != _ONE:
                    raise ArithmeticError("Exterior direction is not normalized")
                return _ONE
            return sum(
                (self[j] * h[k - j] * (-2 * k - j) for j in range(1, k + 1)), _ZERO
            ) * fmpq(1, 2 * k)

        h = Jet(rule)
        return h


def _dot(a, b):
    out = a[0] * b[0]
    for x, y in zip(a[1:], b[1:], strict=True):
        out = out + x * y
    return out


def _Q(u):
    return tuple(_dot(row, u) for row in L(u))


@dataclass(frozen=True)
class Seed:
    masses: tuple
    gravity: object
    u: tuple
    z: tuple
    Y: tuple
    v: tuple

    def __post_init__(self):
        for key, n in [("masses", 3), ("u", 4), ("z", 4), ("Y", 3), ("v", 3)]:
            row = getattr(self, key)
            if len(row) != n:
                raise ValueError("Bad dimension")
            object.__setattr__(self, key, tuple(map(rational, row)))
        object.__setattr__(self, "gravity", rational(self.gravity))
        a, b, c = self.masses
        e, f, g, h = self.u
        valid = (
            min(self.masses) > 0
            and self.gravity > 0
            and self.gravity * (a + b) == 2
            and self.gravity * c <= 3
            and _dot(self.u, self.u) + _dot(self.z, self.z) == 1
            and _dot(self.u, self.u) > 0
            and _dot((-f, e, -h, g), self.z) == 0
            and _dot(self.Y, self.Y) == 1
            and _dot(self.v, self.v) <= 1
        )
        if not valid:
            raise ValueError("Invalid mass, energy, lift or outer normalization")

    @property
    def symmetric(self):
        return (
            self.masses[0] == self.masses[1]
            and self.u == (1, 0, 0, 0)
            and self.Y[2] == 0
            and self.v[2] == 0
        )

    @property
    def initial(self):
        return self.u + self.z + (fmpq(1),) + self.Y + self.v + (fmpq(0),)

    def positions(self, x, y):
        # Caller supplies the current centered Jacobi vectors.
        a, b, c = self.masses
        center = tuple(-s * (c / (a + b + c)) for s in y)
        return (
            tuple(p - q * (b / (a + b)) for p, q in zip(center, x, strict=True)),
            tuple(p + q * (a / (a + b)) for p, q in zip(center, x, strict=True)),
            tuple(s * ((a + b) / (a + b + c)) for s in y),
        )

    def cartesian(self, d):
        d = rational(d)
        x = _Q(self.u)
        y = tuple(c / d for c in self.Y)
        w = tuple(2 * _dot(row, self.z) / _dot(self.u, self.u) for row in L(self.u))
        return self.positions(x, y), self.positions(w, self.v)


def _field(seed, state):
    a, b, c = seed.masses
    gravity = seed.gravity
    u = tuple(A * _C + B * _S for A, B in zip(state[:4], state[4:8], strict=True))
    z = tuple(B * _C - A * _S for A, B in zip(state[:4], state[4:8], strict=True))
    W = state[8]
    Y, v = state[9:12], state[12:15]
    r = _dot(u, u)
    x = _Q(u)

    def g(alpha):
        D = tuple(X + xj.shift(1) * alpha for X, xj in zip(Y, x, strict=True))
        cube = _dot(D, D).inverse_cube()
        return tuple(T * cube for T in D)

    g1, g2 = g(b / (a + b)), g(-a / (a + b))
    tide = tuple((f2 - f1) * (gravity * c) for f1, f2 in zip(g1, g2, strict=True))
    outer = tuple(
        (f1 * a + f2 * b) * (-gravity * (a + b + c) / (a + b))
        for f1, f2 in zip(g1, g2, strict=True)
    )
    Lt = tuple(_dot(col, tide) for col in zip(*L(u)))
    ww = W * W * fmpq(1, 2)
    drift = ww * _dot(z, Lt)
    force = tuple(
        (ww * r * t + zi * drift).shift(2) for t, zi in zip(Lt, z, strict=True)
    )
    clock = W * r
    return (
        tuple(-j * _S for j in force)
        + tuple(j * _C for j in force)
        + ((W * drift).shift(2),)
        + tuple((vi * clock).shift(1) for vi in v)
        + tuple((ai * clock).shift(2) for ai in outer)
        + (clock.shift(1),)
    )


@dataclass(frozen=True)
class State:
    phase: object
    u: tuple
    z: tuple
    W: object
    y: tuple
    v: tuple
    time: object
    positions: tuple

    @property
    def x(self):
        return _Q(self.u)

    @property
    def gap(self):
        return _dot(self.u, self.u)


def _phase_polynomial(row, d):
    # Collect in two sparse rational polynomials once before ball evaluation.
    q = _ZERO
    for coef in reversed(row):
        q = q * d + coef

    def pack(poly):
        return tuple((int(i), int(k), val) for (i, k), val in poly.terms())

    return pack(q.a), pack(q.b)


class Expansion:
    def __init__(self, seed, degree=12, audit=False):
        if degree < 1:
            raise ValueError("Positive degree required")

        def missing(k):
            raise ArithmeticError(f"Series is not causal at order {k}")

        state = [Jet(missing) for _ in range(16)]
        for q, c in zip(state, seed.initial, strict=True):
            q.rows.append(_ONE * c)
        rhs = _field(seed, state)
        for k in range(1, degree + 1):
            for q, f in zip(state, rhs, strict=True):
                j = f[k].integral()
                if audit and (j.derivative() != f[k] or j.a(1, 0) != 0):
                    raise ArithmeticError("Incorrect primitive")
                q.rows.append(j)
        self.seed = seed
        self.rows = tuple(tuple(q.rows) for q in state)
        self.degree = degree
        if audit:
            assert all(f[0] == _ZERO for f in rhs)

    def specialize(self, d, limit):
        return Block(self, rational(d), rational(limit))


class Block:
    def __init__(self, expansion, d, limit):
        self.seed = expansion.seed
        self.degree = expansion.degree
        self.d = d
        self.limit = limit
        ratio = min(256 * limit, 3 * max(limit, 256)) * d
        if limit < 1 or d <= 0 or ratio >= 1:
            raise ValueError(
                "Require a positive inverse distance inside the certified disk"
            )
        self.ratio = ratio
        self.tail = 2 * ratio ** (self.degree + 1) / (1 - ratio)
        self.reduced = tuple(_phase_polynomial(row, d) for row in expansion.rows)
        self.mt = max(k for row in self.reduced for q in row for _, k, _ in q)
        self.mc = max(i for row in self.reduced for q in row for i, _, _ in q)

    def at(self, phase):
        t = phase if isinstance(phase, arb) else arb(rational(phase))
        if not t >= 0 or not t <= self.limit:
            raise ValueError("Phase outside the certified block")
        s, c = t.sin_cos()
        T = [arb(1)]
        C = [arb(1)]
        for _ in range(self.mt):
            T.append(T[-1] * t)
        for _ in range(self.mc):
            C.append(C[-1] * c)

        def val(q):
            return sum((C[i] * T[k] * h for i, k, h in q), arb(0))

        err = arb(0, arb(self.tail))
        row = tuple(val(a) + s * val(b) + err for a, b in self.reduced)
        u = tuple(c * a + s * b for a, b in zip(row[:4], row[4:8], strict=True))
        z = tuple(c * b - s * a for a, b in zip(row[:4], row[4:8], strict=True))
        y = tuple(q / self.d for q in row[9:12])
        return State(
            t,
            u,
            z,
            row[8],
            y,
            row[12:15],
            row[15] / self.d,
            self.seed.positions(_Q(u), y),
        )

    def at_time(self, time, proposal, radius, rounds=5):
        """Safeguarded phase refinement. Success needs certified endpoint signs."""
        target = arb(rational(time))
        if proposal is None:
            a, b = arb(0), arb(self.limit)
            for _ in range(15):
                phase = ((a + b) / 2).mid()
                clock = self.at(phase).time
                if clock < target:
                    a = phase
                elif clock > target:
                    b = phase
                else:
                    break
        else:
            phase = proposal if isinstance(proposal, arb) else arb(rational(proposal))
        rad = arb(rational(radius))
        for _ in range(rounds):
            p = self.at(phase.mid())
            slope = p.W * p.gap
            if not slope > 0:
                raise ValueError("Use a regularized coordinate at a binary")
            phase = (phase.mid() - (p.time - target) / slope).mid()
        l, h = phase - rad, phase + rad
        if not rad > 0 or not self.at(l).time < target or not self.at(h).time > target:
            raise ArithmeticError("Root bracket not certified")
        return self.at(phase + arb(0, rad))

    def _turn(self):
        direction = 2 * _dot(self.seed.u, self.seed.u) - 1
        if _dot(self.seed.u, self.seed.z) or abs(direction) < fmpq(1, 4):
            raise ValueError("Use an initial radial turn of eccentricity at least 1/4")
        return direction > 0  # apocenter

    def minimum(self, index, radius, rounds=5):
        """Enclose one strict inner minimum by its index after the initial turn."""
        apo = self._turn()
        if not isinstance(index, int) or index < 1:
            raise ValueError("Positive minimum index required")
        phase0 = arb.pi() * (index - fmpq(int(apo), 2))
        if not phase0 + 1 < self.limit:
            raise ValueError("Requested turn too close to the horizon")
        phase = phase0
        for _ in range(rounds):
            p = self.at(phase.mid())
            a, b, c = self.seed.masses
            dx = tuple(x * self.d for x in p.x)
            dy = tuple(y * self.d for y in p.y)

            def force(alpha, dx=dx, dy=dy):
                D = tuple(Y + X * alpha for X, Y in zip(dx, dy, strict=True))
                inv3 = _dot(D, D).sqrt() ** (-3)
                return tuple(x * inv3 for x in D)

            f1, f2 = force(b / (a + b)), force(-a / (a + b))
            tide = tuple(
                (q - r) * (self.d**2 * c * self.seed.gravity)
                for r, q in zip(f1, f2, strict=True)
            )
            Lt = tuple(_dot(col, tide) for col in zip(*L(p.u)))
            alpha = _dot(Lt, p.z)
            P = tuple(
                p.W**2 * (p.gap * j + z * alpha) / 2
                for z, j in zip(p.z, Lt, strict=True)
            )
            slope = _dot(p.z, p.z) - p.gap + _dot(p.u, P)
            if not slope > 0:
                raise ArithmeticError("Unresolved minimum slope")
            phase = (phase.mid() - _dot(p.u, p.z) / slope).mid()
        rad = arb(rational(radius))

        def sign(x):
            v = self.at(x)
            return _dot(v.u, v.z)

        if (
            not rad > 0
            or not abs(phase - phase0) + rad < arb.pi() / 12
            or not sign(phase - rad) < 0
            or not sign(phase + rad) > 0
        ):
            raise ArithmeticError("Minimum bracket not certified")
        return self.at(phase + arb(0, rad))

    def count(self, time, radius):
        """Exact number of interior inner minima when both neighbors separate."""
        t = arb(rational(time))
        if not t > 0:
            raise ValueError("Require positive observation time")
        spare = fmpq(int(self._turn()), 2)

        # A floating proposal can jump immediately to the two adjacent indices.
        def guess(x):
            m, e = map(int, x.mid().man_exp())
            return max(0, (m << e) if e >= 0 else (m >> (-e)))

        j = guess(2 * t / arb.pi() + spare)
        left = 0
        high = guess((arb(self.limit) - 1) / arb.pi() + spare)
        trials = [j, j + 1, j - 1]
        if high < 1:
            raise ValueError("No room to certify the next minimum")
        right = high + 1
        while right - left > 1:
            k = trials.pop(0) if trials else (left + right) // 2
            if not left < k < right:
                continue
            s = self.minimum(k, radius).time
            if s < t:
                left = k
            elif s > t:
                right = k
            else:
                raise ArithmeticError("Observation may be at a minimum")
        if right > high:
            raise ValueError("No room to certify the next minimum")
        return left

    def collision(self, index, radius, rounds=3):
        """Certified indexed binary for the perpendicular symmetric subfamily."""
        if not self.seed.symmetric or not isinstance(index, int) or index <= 0:
            raise ValueError(
                "Require a symmetric seed, a small ratio, and a positive index"
            )
        phase0 = arb.pi() * fmpq(2 * index - 1, 2)
        if not phase0 + 1 < self.limit:
            raise ValueError("Requested root too close to the horizon")
        phase = phase0
        rad = arb(rational(radius))
        for _ in range(rounds):
            p = self.at(phase.mid())
            phase = (phase.mid() - p.u[0] / p.z[0]).mid()
        l, h = phase - rad, phase + rad
        sign = 1 if index % 2 else -1
        if (
            not rad > 0
            or not abs(phase - phase0) + rad < fmpq(1, 4)
            or not sign * self.at(l).u[0] > 0
            or not sign * self.at(h).u[0] < 0
        ):
            raise ArithmeticError("Binary bracket not certified")
        return self.at(phase + arb(0, rad))


def unequal():
    return Seed(
        (1, 2, 3),
        fmpq(2, 3),
        (fmpq(3, 5), 0, 0, 0),
        (0, 0, fmpq(4, 5), 0),
        (fmpq(2, 3), fmpq(1, 3), fmpq(2, 3)),
        (fmpq(-1, 3), fmpq(2, 3), fmpq(2, 3)),
    )


def perpendicular():
    return Seed((1, 1, 3), 1, (1, 0, 0, 0), (0, 0, 0, 0), (1, 0, 0), (0, 1, 0))


def run_example(bits=720):
    with ctx.workprec(bits):
        d = fmpq(1, 2**96)
        for seed in [unequal(), perpendicular()]:
            block = Expansion(seed, 12, True).specialize(d, 2**43)
            if seed.symmetric:
                z = block.collision(2**40, fmpq(1, 2**350))
            else:
                z = block.at_time(2**40, 2**41, fmpq(1, 2**350), 12)
            print("phase", z.phase)
            print("time", z.time)
            print("inner", z.x, z.gap)
            print("outer", z.y)


if __name__ == "__main__":
    run_example()

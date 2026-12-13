"""Independent arithmetic verification of accelerated orbit queries.

These paths start at the exact algebraic contact. The program under test
sees ordinary Cartesian data, constructs its *own* lifted chart, and steps
forward or backward. Do not compare the two internal clocks directly.
Only physical times and positions are chart independent.

Each reference step uses an Arb polynomial and the entire defect through
degree 10(N-1). Its error proof uses a scalar Gronwall bound on an
enlarged tube, independently of the Lean validator. No use of the Lean
step order, radii, clock probes, answer, or chosen chart to generate the
reference trajectory.
"""

from dataclasses import dataclass

from cases import binary
from equations import (
    I,
    field,
    gradient_field,
    hopf,
    parts,
    require,
    scale,
)
from flint import arb as R
from flint import arb_series as S
from flint import ctx
from flint import fmpq as Q
from impact import centered
from recurrence import horner


def maxup(seq):
    return max(x.upper() for x in seq)


class Lip:
    """Natural interval extension plus an upper bound on the absolute
    row sum of the derivative on a rectangular tube."""

    __slots__ = ("d", "x")

    def __init__(self, x, d=0):
        self.x = R(x)
        self.d = R(d).upper()

    def __add__(self, b):
        if not isinstance(b, Lip):
            b = Lip(b)
        return Lip(self.x + b.x, self.d + b.d)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __neg__(self):
        return Lip(-self.x, self.d)

    def __mul__(self, b):
        if not isinstance(b, Lip):
            b = Lip(b)
        return Lip(self.x * b.x, abs(self.x) * b.d + abs(b.x) * self.d)

    __rmul__ = __mul__

    def __truediv__(self, b):
        require(not isinstance(b, Lip) and b != 0, "nonconstant divisor")
        return Lip(self.x / b, self.d / abs(b))


def coefficients(data, seed, step, n):
    rows = [tuple(a.mid() for a in seed)]
    for m in range(n - 1):
        ctx.cap = m + 1
        z = tuple(S(list(c)) for c in zip(*rows, strict=True))
        rhs = field(data, z)
        require(all(a.prec > m for a in rhs), "short jet")
        rows.append(tuple((a[m] * step / (m + 1)).mid() for a in rhs))
    return rows


def gronwall(data, seed, step, rows, padding, audit):
    """For the real polynomial p on [0,1], evaluate the full polynomial
    r=step*F(p)-p'. Bound each component by its coefficient sum. Include
    any discrepancy between seed and p(0) before applying Gronwall.
    E<padding implies the solution never leaves this tube."""
    n = len(rows)
    ctx.cap = 10 * (n - 1) + 1
    cols = tuple(zip(*rows, strict=True))
    path = tuple(S(list(c)) for c in cols)
    rhs = field(data, path)
    rmax = R(0)
    for p, f in zip(path, rhs, strict=True):
        require(f.prec >= ctx.cap, "unresolved polynomial tail")
        # The derivative has degree n-2. Rebuild it at full precision.
        dp = S([k * p[k] for k in range(1, n)])
        defect = step * f - dp
        require(defect.prec >= ctx.cap, "defect truncated")
        rmax = max(rmax, sum((abs(x) for x in defect.coeffs()), R(0)).upper())
    if audit:
        # Compare with centered multiquadratic Hamiltonian differentiation.
        # No use of the explicit field formula inside gradient_field.
        ref = gradient_field(data, path)
        for a, b in zip(rhs, ref, strict=True):
            require(b.prec >= ctx.cap, "short gradient series")
            require(
                all(c.contains(0) for c in (a - b).coeffs()), "Hamiltonian disagreement"
            )
    tube = tuple(
        Lip(c[0] + R(0, sum((abs(z) for z in c[1:]), padding)), 1) for c in cols
    )
    L = maxup(v.d * abs(step) for v in field(data, tube))
    init = maxup(abs(x - y) for x, y in zip(seed, rows[0], strict=True))
    E = ((init + rmax) * L.exp()).upper()
    require(E < padding, f"tube too small: {E} >= {padding}, L={L}, defect={rmax}")
    return E, L, rmax


def show(x):
    return x.str(8)


@dataclass
class Arc:
    data: object
    rows: tuple
    error: R
    L: R
    defect: R

    def value(self, u):
        return tuple(x + R(0, self.error) for x in horner(self.rows, u))

    def stamp(self, u):
        z = self.value(u)
        require(z[-1] > 0, "height")
        return z[-2] / z[-1]

    def bracket(self, T, depth=90):
        l, r = R(0), R(1)
        direction = 1 if self.stamp(l) < self.stamp(r) else -1
        side = lambda u: direction * (self.stamp(u) - T)
        require(side(l) < 0 < side(r), "target not strictly enclosed")
        for _ in range(depth):
            m = (l + r) / 2
            w = side(m)
            if w < 0:
                l = m
            elif w > 0:
                r = m
            else:
                a, b = (l + m) / 2, (m + r) / 2
                if not side(a) < 0 < side(b):
                    break
                l, r = a, b
        require(side(l) < 0 < side(r), "lost bracket")
        return l, r


BASE_PAD = Q(1, 10**17)


def certify(data, seed, step, n=48, audit=False, pad=BASE_PAD):
    rows = coefficients(data, seed, step, n)
    E, L, r = gronwall(data, seed, step, rows, R(pad), audit)
    return Arc(data, tuple(rows), E, L, r)


def read(data, z):
    U, _, _, h = parts(z)
    require(h > 0, "projection without positive height")
    return centered(data, tuple(hopf(scale(1 / h, p)) for p in U))


if __name__ == "__main__":
    ctx.prec = 390
    for i in I:
        a = binary(i)
        z = tuple(R(q) for q in a.initial)
        for j in range(7):
            A = certify(a.system, z, Q(12), 48, j == 0)
            z = A.value(R(1))
            print(
                i,
                j,
                show(A.stamp(R(1))),
                show(A.L),
                show(A.defect),
                show(A.error),
                flush=True,
            )

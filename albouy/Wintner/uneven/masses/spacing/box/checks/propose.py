"""Reconstruct the optional witness files for the four mass intervals.

Requires mpmath 1.3.0. Its only role is to suggest four sites and five
angular coordinates for each order. Lean checks their adequacy, including
all intermediate dyadic values. This program is outside the proof.
"""

import argparse
from functools import lru_cache
from itertools import permutations
from pathlib import Path

from mpmath import mp

if not __debug__:
    raise SystemExit("Run without -O so that sanity checks are enabled.")

# Lower terms. Solve the normalized central equations and propose
# the roots of the two projective direction polynomials.
indices = range(4)


def centered(m):
    def equation(*x):
        return [
            x[i]
            + sum(m[j] * (-1 if i > j else 1) / (x[i] - x[j]) ** 2 for j in indices if i != j)
            for i in indices
        ]

    y = mp.findroot(equation, (-2, -0.5, 0.5, 2), tol=mp.mpf("1e-76"), maxsteps=50)
    assert all(y[i] < y[i + 1] for i in range(3))
    return y


def det(X, Y, Z):
    return sum(
        (1 if (j - i) % 3 == 1 else -1) * (X[i] - X[0]) * (Y[j] - Y[0]) * (Z[k] - Z[0])
        for i, j, k in permutations((1, 2, 3))
    )


def low(mu, X, lam):
    def M(x):
        return [
            sum(mu[j] * (x[j] - x[i]) / abs(X[j] - X[i]) ** 3 for j in indices if j != i)
            for i in indices
        ]

    def h(y, z):
        return [
            sum(
                mu[j]
                * (y[j] - y[i])
                * (z[j] - z[i])
                / ((X[j] - X[i]) * abs(X[j] - X[i]) ** 3)
                for j in indices
                if j != i
            )
            for i in indices
        ]

    def L(x):
        return [u + lam * v for u, v in zip(M(x), x)]

    tr = -sum(mu[j] / abs(X[j] - X[i]) ** 3 for i in indices for j in indices if j != i) + lam

    def values(t):
        Y = [0, 0, 1, t]
        Z = h(Y, Y)
        P = det(X, Y, M(Y))
        J = det(X, Y, Z) / 8
        G = (
            -det(X, Y, L(Z)) / 96
            + det(X, Y, h(Y, L(Y))) / 20
            + det(X, L(Y), Z) / 16
            - (7 * tr + 37 * lam) * J / 60
        )
        return P, J, G

    return values


def polynomial(f, k):
    return list(
        mp.lu_solve(
            mp.matrix([[mp.mpf(i) ** j for j in range(k + 1)] for i in range(1, k + 2)]),
            mp.matrix([f(mp.mpf(i)) for i in range(1, k + 2)]),
        )
    )


def propose(m):
    # Refine all four sites to the working precision.
    def equations(*x):
        return [
            x[i]
            + sum(m[j] * (-1 if i > j else 1) / (x[i] - x[j]) ** 2 for j in indices if i != j)
            for i in indices
        ]

    y = mp.findroot(equations, tuple(centered(m)), tol=mp.eps * 1024, maxsteps=50)
    scale = 2 / (y[1] - y[0])
    mu = [195 * v / m[0] for v in m]
    X = [(v - y[0]) * scale for v in y]
    lam = (195 / m[0]) / scale**3
    f = low(mu, X, lam)
    roots = []
    for p, k in [(0, 2), (2, 3)]:
        coeff = polynomial(lambda t: f(t)[p], k)
        rr = mp.polyroots(coeff[::-1], maxsteps=250, extraprec=200)
        if not all(t.imag == 0 for t in rr):
            raise ValueError((m, "non-real roots", rr))
        roots.append([int(mp.nint(t.real * C)) for t in sorted(rr)])
    return [int(mp.nint(v * C)) for v in y], roots


# Integer arithmetic. A pair (n,e) denotes [n-e,n+e] / 2**256.
C = 1 << 256


def ev(s):
    if isinstance(s, B):
        return s
    if not isinstance(s, int):
        raise TypeError(s)
    return B(C * s)


class B:
    __slots__ = ("n", "e")

    def __init__(self, n, e=0):
        if e < 0 or type(n) is not int:
            raise ValueError((n, e))
        self.n = n
        self.e = e

    def __neg__(x):
        return B(-x.n, x.e)

    def __add__(x, y):
        y = ev(y)
        return B(x.n + y.n, x.e + y.e)

    __radd__ = __add__

    def __sub__(x, y):
        y = ev(y)
        return B(x.n - y.n, x.e + y.e)

    def __rsub__(x, y):
        return ev(y) - x

    def __mul__(x, y):
        y = ev(y)
        if x.n == x.e == 0 or y.n == y.e == 0:
            return B(0)
        return B(x.n * y.n // C, (abs(x.n) * y.e + abs(y.n) * x.e + x.e * y.e) // C + 2)

    __rmul__ = __mul__

    def __truediv__(x, y):
        y = ev(y)
        den = abs(y.n) - y.e
        if den <= 0:
            raise ZeroDivisionError(y)
        q = x.n * C // abs(y.n)
        if y.n < 0:
            q = -q
        return B(q, (C * x.e + abs(q) * y.e + abs(y.n)) // den + 1)

    def __rtruediv__(x, y):
        return ev(y) / x

    def grow(self, e):
        return B(self.n, self.e + e)

    def sign(self):
        return int(self.n > self.e) - int(self.n < -self.e)

    def bits(self):
        return abs(self.n).bit_length() - max(self.e, 1).bit_length()

    def __repr__(self):
        return f"({self.n / C:.5e} +- {self.e / C:.2g})"


def sq(p):
    return p * p


def cu(p):
    return sq(p) * p


def order(x, i, j):
    return x[j] - x[i] if i < j else x[i] - x[j]


def delta(x, i, j):
    return x[j] - x[i]


def plus(f):
    return f(0) + f(1) + f(2) + f(3)


def force(m, K, Y):
    f = [plus(lambda j: m[j] * K[i, j] * delta(Y, i, j)) for i in indices]
    return [e - f[0] for e in f]


def bracket(X, Y, Z):
    def a(i, j, k):
        return delta(X, 0, i) * (
            delta(Y, 0, j) * delta(Z, 0, k) - delta(Y, 0, k) * delta(Z, 0, j)
        )

    return a(1, 2, 3) + a(2, 3, 1) + a(3, 1, 2)


class Chart:
    def __init__(self, m, y):
        self.m = m
        assert all(a.sign() == 1 for a in m)
        assert all(y[i] < y[i + 1] for i in range(3))
        ys = [B(a) for a in y]

        def term(i, j):
            if i == j:
                return ev(0)
            f = m[j] / sq(delta(ys, i, j))
            return f if i < j else -f

        defect = [ys[i] + plus(lambda j: term(i, j)) for i in indices]
        r = max(abs(a.n) + a.e for a in defect)
        u = [a.grow(r) for a in ys]
        k = (u[1] - u[0]) / 2
        fac = m[0] / 195
        self.mu = [p / fac for p in m]
        self.x = [ev(0), ev(2), (u[2] - u[0]) / k, (u[3] - u[0]) / k]
        self.l = cu(k) / fac
        if not all(delta(self.x, i, i + 1).sign() == 1 for i in range(3)):
            raise ValueError("unresolved order")
        self.K = {
            (i, j): (cu(1 / order(self.x, i, j)) if i != j else ev(0))
            for i in indices
            for j in indices
        }
        self.sq = {
            (i, j): (1 / sq(delta(self.x, i, j)) if i != j else ev(0))
            for i in indices
            for j in indices
        }
        self.tr = plus(
            lambda j: self.mat([ev(int(j == k)) for k in indices])[j] if j else ev(0)
        )
        self.ratio = (7 * (self.tr + self.l) + 37 * self.l) / 60

    def mat(self, Y):
        return force(self.mu, self.K, Y)

    def tang(self, Y):
        return [a + self.l * b for a, b in zip(self.mat(Y), Y)]

    def pair(self, Y, Z):
        H = {
            (i, j): (
                self.K[i, j] * (delta(Y, i, j) / delta(self.x, i, j)) if i != j else ev(0)
            )
            for i in indices
            for j in indices
        }
        return force(self.mu, H, Z)

    def low(self, s, t):
        X = self.x
        T = [0, 0, ev(s), ev(t)]
        Z = self.pair(T, T)
        P = bracket(X, T, self.mat(T))
        J = bracket(X, T, Z) / 8
        Q = self.tang(T)
        G = (
            -bracket(X, T, self.tang(Z)) / 96
            + bracket(X, T, self.pair(T, Q)) / 20
            + bracket(X, Q, Z) / 16
            - self.ratio * J
        )
        return P, J, G


CUB = ((24, -36, 24, -6), (-26, 57, -42, 11), (9, -24, 21, -6), (-1, 3, -3, 1))
QUART = (
    (120, -240, 240, -120, 24),
    (-154, 428, -468, 244, -50),
    (71, -236, 294, -164, 35),
    (-14, 52, -72, 44, -10),
    (1, -4, 6, -4, 1),
)


def fit(mat, f):
    sample = [f(i + 1) for i in range(len(mat))]
    return [sum(x * y for x, y in zip(row, sample)) for row in mat]


def rem(P, Q):
    c = Q[-1]
    d = P[-1]
    e = c * P[-2] - d * Q[-2]
    return [c * (c * P[i] - (d * Q[i - 1] if i else 0)) - e * Q[i] for i in range(len(Q) - 1)]


# Propose the site and direction data.
def radius(labels, z):
    m = [ev(j).grow(1 << 57) for j in labels]
    X = list(map(B, z))

    def term(i, j):
        if i == j:
            return ev(0)
        v = m[j] / sq(X[j] - X[i])
        return v if i < j else -v

    return max(abs(d.n) + d.e for i in range(4) for d in [X[i] + plus(lambda j: term(i, j))])


def inputs():
    mp.dps = 125
    return {
        "".join(map(str, m)): propose(tuple(mp.mpf(x) for x in m))
        for m in permutations((1, 2, 3, 4))
        if m[0] < m[3]
    }


def vector(v):
    return "![" + ",\n      ".join(map(str, v)) + "]"


def datum(name, data):
    z, (a, b) = data
    R = radius(tuple(map(int, name)), z)
    return f"""def row{name} : Data where
  labels:=![{",".join(name)}]
  sites:={vector(z)}
  error:={R}
  tilt:={vector(a)}
  flat:={vector(b)}
"""


HEADER = """module

public import LineBox.Band

@[expose] public section
noncomputable section
namespace LineBox
open scoped Matrix
set_option maxHeartbeats 100000000

"""


def witness(target, D):
    text = HEADER
    for name, data in D.items():
        text += datum(name, data) + "\n"
        text += f"theorem initial{name} : row{name}.short=true := by decide +kernel\n\n"
    (target / "Witness.lean").write_text(text + "end LineBox\n")


# Higher terms use the outward rounding of LineBox.Slim.times.
def mul(a, b):
    # The shifted representation is only used after computing all seed terms.
    n = a.n * b.n // C
    assert n > -(1 << 512)
    return B(n, (abs(a.n) * b.e + abs(b.n) * a.e + a.e * b.e) // C + 2)


def build(ch, t, b, r, a, u, z):
    # Compute two determinants together from the initial rows and edge series.
    X = ch.x
    T = [ev(j) for j in (0, 0, 1, t)]
    zero = [ev(0)] * 4
    cols = (
        [X, [b * v for v in T]],
        [zero, [u * x + (r * x + v) for v, x in zip(T, X)]],
        [zero, X],
    )
    E = [ch.K]
    norms = {}

    def conv(v, k, i, j):
        return sum(mul(delta(v[w], i, j), delta(v[k - w], i, j)) for w in range(k + 1))

    def det(n):
        def term(A, D, F, i, j, k):
            def calc(row, h):
                return mul(delta(D, 0, row), delta(F, 0, h))

            return mul(delta(A, 0, i), calc(j, k) - calc(k, j))

        return sum(
            term(cols[0][deg], cols[1][p], cols[2][n - deg - p], i, j, k)
            for deg in range(n + 1)
            for p in range(n + 1 - deg)
            for i, j, k in ((1, 2, 3), (2, 3, 1), (3, 1, 2))
        )

    for n in range(1, 9):
        E.append({})
        for i in indices:
            for j in indices:
                if i == j:
                    E[n][i, j] = ev(0)
                    continue
                norms[n, i, j] = (
                    conv(cols[0], n, i, j)
                    + conv(cols[1], n, i, j)
                    + mul(z, conv(cols[2], n, i, j))
                )
                E[n][i, j] = mul(
                    ch.sq[i, j],
                    sum(
                        mul(ev(-(2 * n + k)) / (2 * n), mul(norms[k, i, j], E[n - k][i, j]))
                        for k in range(1, n + 1)
                    ),
                )
        coefficient = mul(a, ev(1) / (n * (n + 1)))
        drift = ch.l * (ev(1) - ev((n - 1) * n) / 2)
        for W in cols:
            F = [
                sum(
                    mul(
                        ch.mu[j],
                        sum(mul(E[k][i, j], delta(W[n - k], i, j)) for k in range(n + 1)),
                    )
                    for j in indices
                    if i != j
                )
                for i in indices
            ]
            W.append([mul(coefficient, (F[i] - F[0]) + mul(drift, W[n][i])) for i in indices])
        yield n + 1, lambda: det(n + 1)


def run(ch, t, b, r, n, a, u, z):
    for k, det in build(ch, t, b, r, a, u, z):
        if n == k:
            return det()
    raise ValueError(n)


def ball(v):
    return f"⟨{v.n},{v.e},true⟩"


def calculate(ch, half, root):
    err = 1 << (70 if half else 77)
    t = B(root, err)
    left, right = [ch.low(1, B(root + i))[0 if half else 2] for i in (-err, err)]
    assert left.sign() * right.sign() == -1
    P, J, _ = ch.low(1, t)
    assert (J if half else P).sign()
    r = ev(0) if half else (-4) * J / P
    b = ev(1) / 2 if half else ev(0)

    def row(n, i, u, z):
        a = ev(i)
        val = run(ch, t, b, r, n, a, ev(u), ev(z))
        return val / (a * a if (not half and n == 8) else a)

    p = row(6, 1, 1, 0) - row(6, 1, 0, 0) if half else ev(1)
    assert p.sign()

    @lru_cache(None)
    def pitch(i):
        return -row(6, i, 0, 0) / p if half else ev(0)

    j = 7 if half else 8
    s = row(j, 1, pitch(1), 1) - row(j, 1, pitch(1), 0)
    assert s.sign()
    vals = []
    for i in range(1, 6):
        u = pitch(i)
        z = -row(j, i, u, 0) / s
        # Zero placeholder for unused fifth cubic term.
        f, g = ev(0), ev(0)
        for k, det in build(ch, t, b, r, ev(i), ev(u), z):
            if i <= 4 and k == (8 if half else 7):
                f = det() / ev(i)
                if not half:
                    f = i * f
            if k == 9:
                g = det() / ev(i)
        vals.append((f, g))
    R = fit(CUB, lambda i: vals[i - 1][0])
    S = fit(QUART, lambda i: vals[i - 1][1])
    T = rem(S, R)
    U = rem(R, T)
    result = rem(T, U)[0]
    assert result.sign()
    return (
        p,
        s,
        vals,
        (left.bits(), right.bits(), p.bits() if half else 999, s.bits(), result.bits()),
    )


def emit(name, tag, p, s, vals):
    k, i = tag
    mode = "true" if k == "H" else "false"
    w = "case" + name + tag
    table = f"(Packet.table{k} row{name} {i})"
    defs = (
        f"""def {w} : Packet where
  p:={ball(p)}
  s:={ball(s)}
  samples:=!["""
        + ",\n             ".join(
            "(" + ball(f) + ",\n              " + ball(g) + ")" for f, g in vals
        )
        + "]\n"
    )
    checks = f"""
theorem {w}pre : Packet.prelim{k} row{name} {i}=true := by decide +kernel
theorem {w}cost : {w}.stage {table} {mode}=true := by decide +kernel
"""
    for a in range(1, 6):
        checks += (
            f"theorem {w}n{a} : {w}.sample {table} {mode} {a}=true := by decide +kernel\n"
        )
    checks += (
        f"""
theorem row{name}{tag} : row{name}.test{k} {i}=true :=
  Packet.accept{k} row{name} {i} {w}pre {w}cost
    ⟨"""
        + ",".join(f"{w}n{i}" for i in range(1, 6))
        + "⟩\n\n"
    )
    return defs + checks


def generate(target, D):
    print("Bit length differences for left sign, right sign, pitch, weight, remainder")
    best = []
    for name, (z, roots) in D.items():
        labels = tuple(map(int, name))
        chart = Chart([ev(i).grow(1 << 57) for i in labels], z)
        text = HEADER.replace("LineBox.Band", "LineBox.Witness\npublic import LineBox.Pieces")
        tags = []
        local = []
        for k, row in zip(("H", "Z"), roots):
            for i, root in enumerate(row):
                p, s, Y, margin = calculate(chart, k == "H", root)
                tag = k + str(i)
                text += emit(name, tag, p, s, Y)
                tags.append(tag)
                local.append(margin)
        print(name, "minimum differences", *map(min, zip(*local)), flush=True)
        best += local
        text += (
            f"theorem done{name} : Chosen ![{','.join(name)}] :=\n  certify (d:=row{name}) initial{name}\n    "
            + " ".join("row" + name + f for f in tags)
            + "\n\nend LineBox\n"
        )
        (target / f"Order{name}.lean").write_text(text)
    print(len(best), "directions, minima", *map(min, zip(*best)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="New output directory")
    target = parser.parse_args().directory
    target.mkdir(parents=True, exist_ok=False)
    data = inputs()
    witness(target, data)
    generate(target, data)
    check_dir = Path(__file__).resolve().parent.parent / "LineBox"
    files = sorted(target.glob("*.lean"))
    assert len(files) == 13
    for file in files:
        if (check_dir / file.name).read_bytes() != file.read_bytes():
            raise SystemExit(f"Difference in {file.name}")
    print("All 13 proposed files agree byte for byte.")


if __name__ == "__main__":
    main()

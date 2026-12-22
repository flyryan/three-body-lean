"""Symbolic sign screens for the symmetric ordered site. Experimental only."""

from pathlib import Path
import sys, math

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from flint import fmpq_mpoly_ctx, fmpq
import span_test as jet

R = fmpq_mpoly_ctx.get(["r", "e"])
r0, e0 = R.gens()
o, unit = r0 * 0, 1 + 0 * r0


def conv(x):
    return x if isinstance(x, Q) else Q(x + o)


class Q:
    def __init__(self, a, b=unit):
        assert b
        if not a:
            self.n, self.d = o, unit
            return
        if b == 1:
            self.n, self.d = a, b
            return
        g = a.gcd(b)
        a, b = a / g, b / g
        c = b.leading_coefficient()
        self.n, self.d = a / c, b / c

    def __add__(self, v):
        v = conv(v)
        return Q(self.n * v.d + self.d * v.n, self.d * v.d)

    __radd__ = __add__

    def __mul__(self, v):
        v = conv(v)
        return Q(self.n * v.n, self.d * v.d)

    __rmul__ = __mul__

    def __neg__(self):
        return Q(-self.n, self.d)

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return v + (-self)

    def __truediv__(self, v):
        v = conv(v)
        return Q(self.n * v.d, self.d * v.n)

    def __rtruediv__(self, v):
        return conv(v) / self

    def __pow__(self, k):
        if k < 0:
            return Q(self.d ** (-k), self.n ** (-k))
        return Q(self.n**k, self.d**k)

    def __bool__(self):
        return bool(self.n)

    def __str__(self):
        return f"({self.n})/({self.d})"

    def dims(self):
        return self.n.degrees(), self.d.degrees()

    def value(self, r, e):
        def ev(p):
            return sum(
                (int(c.p) / int(c.q)) * r ** int(i) * e ** int(j)
                for (i, j), c in p.to_dict().items()
            )

        return ev(self.n) / ev(self.d)

    def fact(self):
        print(self.n.factor(), self.d.factor())


r, e, q, one = map(Q, (r0, e0, o, unit))
X = [q, one, one + r, 2 + r]
Y = [q, e, 1 + e, one]
E = [q, one, one, q]
# Central mass pencil, with contraction coefficient one.
p, t, v, s = one, (1 + r) ** (-2), (2 + r) ** (-2), r ** (-2)
pf = p * p - t * t + v * s


def masses(H, L):
    A = [[0, -p, t, -s], [p, 0, -v, t], [-t, v, 0, -p], [s, -t, p, 0]]
    return [sum(a * (H - L * u) for a, u in zip(row, X)) / pf for row in A]


def moment(m, T=Y, Z=E, i=1, j=0):
    W = [q, q, q, q]
    for a in range(4):
        for b in range(a + 1, 4):
            d = X[b] - X[a]
            val = ((T[b] - T[a]) / d) ** i * ((Z[b] - Z[a]) / d) ** j / d**2
            W[a] += m[b] * val
            W[b] -= m[a] * val
    F, G, H = [y - x for x, y in zip(W, W[1:])]
    k = (F + H) / 2
    l = G - r * k
    return k, l, (F - H) / 2 - e * l


def frame():
    B = masses(1, 0)
    C = masses(X[3] / 2, 1)
    skew = -moment(C)[2] / moment(B)[2]
    m = [v + skew * w for v, w in zip(C, B)]
    assert not moment(m)[2]
    assert not (moment(m, i=0)[0] + 1)
    d = -moment(m, i=2)[2]
    return m, [d * z for z in E], skew


def vector(m, Z):
    data = {"l": one}
    for i in range(7):
        for j in range((6 - i) // 2 + 1):
            if i + 2 * j > 6:
                continue
            try:
                slots = jet.force(i, j)
            except KeyError:
                continue
            u = moment(m, Z=Z, i=i, j=j)
            for z, t in zip((u[0], u[1], u[2] / Z[1]), slots):
                if not t:
                    assert not z
                elif t == 1:
                    assert not (z + 1)
                else:
                    data[str(t).lstrip("-")] = z if str(t).startswith("-") else -z
    return data


def unpack(data, poly):
    terms = [q] * (1 + poly.degrees()[0])
    for powers, c in poly.to_dict().items():
        v = conv(c)
        for name, n in zip(jet.base[1:], powers[1:]):
            if n:
                v *= data[name] ** int(n)
        terms[powers[0]] += v
    return terms


def test():
    m, Z, w = frame()
    print("skew", w.dims())
    print("Z", Z[1].dims())
    z = vector(m, Z)
    print("atoms", sorted(z))
    p, h, g, s = jet.eliminated()
    for a in (p, h, g, s):
        v = unpack(z, a)
        print("row", *[u.dims() for u in v], *[u.value(0.2, -0.17) for u in v])


if __name__ == "__main__":
    test()

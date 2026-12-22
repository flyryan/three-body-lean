"""Compare cleared, projected moment equations with direct Cartesian volumes."""

from functools import cache
from math import prod
from clear import extract
from raw import C, X, t, h, one, zero, site, direct, solve, branches, at

tags, tables = extract()


def moment(m, T, W):
    @cache
    def op(i, j):
        def rel(D, x, y):
            return (D[y] - D[x]) / (X[y] - X[x])

        def b(x):
            return sum(
                m[y]
                * (1 if y > x else -1)
                / (X[x] - X[y]) ** 2
                * rel(T, x, y) ** i
                * rel(W, x, y) ** j
                for y in range(4)
                if x != y
            )

        d = [b(i) for i in range(4)]
        a = (d[1] - d[0]) / 2
        b2 = d[2] - d[0] - a * X[2]
        b3 = d[3] - d[0] - a * X[3]
        assert T[2] * W[3] - T[3] * W[2] == one
        return a, b2 * W[3] - b3 * W[2], T[2] * b3 - T[3] * b2

    return op


def diagram(swap, Tau, y, l):
    T, W = (zero, zero, Tau, one), (zero, zero, -one, zero)
    if not swap:
        T, W = (zero, zero, one, Tau), (zero, zero, zero, one)
    return moment(site.weights(X, y, l), T, W)


def form(q, V):
    def read(k, r, F):
        return sum(
            c * q ** (k - sum(a >= 61 for a in keys)) * prod(V[a] for a in keys)
            for c, keys in F
        )

    rows = {
        n: {(k, r): read(k, r, F) for k, r, F in t["terms"]} for n, t in tables.items()
    }
    s, b = rows[7][0, 0], rows[7][1, 0]
    v, f, u = rows[8][0, 0], rows[8][1, 0], rows[8][0, 1]
    D = b * v - f * s

    def last(n):
        z = rows[n]
        J = z[0, 0] * b**2 - z[1, 0] * b * s + z[2, 0] * s**2
        K = z[1, 1] * s - z[0, 1] * b
        X = u * J + K * D
        return X if n == 9 else u * X + z[0, 2] * D**2

    return rows, last(9), last(10)


def eq(R):
    l = -R(0, 0)[0]
    U, V, P = R(1, 0)
    K = R(2, 0)[2]
    Cp = 24 * (R(0, 1)[2] - l) - 94 * V
    N = 35 * R(2, 0)[1] - 24 * (U + R(1, 1)[2])
    return P, K, Cp, N, 2 * P * N + K * Cp


def compute(R, d, p, q, lead, rat):
    l = -R(0, 0)[0]
    U, V, P = R(1, 0)
    alpha = d * U - l * p

    @cache
    def base(i, j):
        if not i + j:
            return -l, zero, zero
        x, y, z = R(i, j)
        W = q if i + j >= 3 else one
        A = d ** (i + j - 1)
        if j > 0:
            s = A * P ** (j - 1) * W * z
        elif i == 1:
            s = one
        elif i == 2:
            s = lead
        else:
            s = rat(i, z)
        return x * d * A * P**j * W, y * A * P**j * W, s

    @cache
    def read(i, j, r, s, k, n):
        if i:
            return p * read(i - 1, j, r, s, k, n) + read(i - 1, j, r + 1, s, k, n)
        if j:
            return (
                alpha * read(i, j - 1, r, s, k, n)
                + V * read(i, j - 1, r + 1, s, k, n)
                + read(i, j - 1, r, s + 1, k, n)
            )
        return (q if n >= 3 and r + s < 3 else one) * base(r, s)[k]

    def new(i, j):
        x, y, z = (read(i, j, 0, 0, k, i + j) for k in range(3))
        y -= V * z
        x -= p * y + alpha * z
        return x, y, z

    vv = {
        k: new(int(f[1]), int(f[2]))["XYZ".index(f[0])] if f != "l" else l
        for f, k in tags.items()
    }
    return form(q, vv)


def general(swap=False, Tau=t, y=h, l=one):
    R = diagram(swap, Tau, y, l)
    P, K, Cp, N, G = eq(R)
    rows, short, long = compute(R, P, -K / 2, one, K, lambda i, z: P ** (i - 2) * z)
    assert rows[6][0, 0] == -G / 2
    return G, short, long


def bad(swap, i, m):
    R = diagram(swap, one * i, one * m, one)
    P, K, Cp, N, G = eq(R)
    assert not P and not K and Cp
    p = N / Cp
    if i == -7:
        q = zero
        rat = lambda j, z: z
    else:
        q = one
        B = diagram(swap, t, one, zero)
        C = diagram(swap, t, zero, one)
        L = B(1, 0)[2]
        H = -C(1, 0)[2]

        def qi(j):
            f = L * C(j, 0)[2] + H * B(j, 0)[2]
            assert not f.subs({0: i})
            return f.derivative(0).subs({0: i})

        assert qi(2)

        def rat(j, z):
            return (
                (B(j, 0)[2] + qi(j) / qi(2) * (-2 * p * L - B(2, 0)[2]))
                / L.subs({0: i})
            ).subs({0: i})

    rows, short, long = compute(R, one, p, q, -2 * p, rat)
    assert not rows[6][0, 0] and short
    return [at(k, 0, 0) for k in [Cp, p, short, long]]


if __name__ == "__main__":
    for s in (False, True):
        P, J, g, B = direct(s)
        x, y = solve(B)
        G, b, c = general(s)
        print("swap", s)
        for f, v, k in zip((G, b, c), (g, x, y), (56, 28, 64)):
            assert f == k * v and f != -k * v
            print(f.degrees()[::4], len(f), "ratio", k)
        assert (
            not general(False, t, one, zero)[0].gcd(general(False, t, one, zero)[1]) - 1
        )
        assert general(True, zero, one, zero)[0]
        assert (
            general(True, zero, h, one)[0].gcd(general(True, zero, h, one)[1]) == h - 7
        )
        for i, j, k in branches[s]:
            data = bad(s, i, j)
            assert (
                data
                == {
                    0: [21, 16, 63, 48] if not s else [26, 53, 65, 45],
                    2: [52, 15, 17, 27],
                    4: [64, 24, 26, 65],
                    -7: [47, 8, 22, 54],
                }[i]
            )
            print(i, j, data)

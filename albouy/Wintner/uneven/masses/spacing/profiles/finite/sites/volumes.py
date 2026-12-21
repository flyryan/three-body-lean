"""Optional arithmetic for Limiting velocities on a line.

Run with Python 3.12 or later, python-flint 0.9.0 and assertions enabled.
The calculation uses exact coefficients. It neither reads Lean files nor
provides input to Lean. The order of variables is the one in the paper.
"""

from functools import cache
from itertools import permutations
from math import lcm, gcd, prod

from flint import fmpq_mpoly_ctx, nmod_mpoly_ctx, nmod_mat

if not __debug__:
    raise SystemExit("Remove -O before running the checks.")

X = (0, 2, 3, 6)
C31 = nmod_mpoly_ctx.get(["t", "m"], 31)
t31, m31 = C31.gens()
one31 = 1 + 0 * t31
zero31 = 0 * t31


def weights(X, H, L):
    """Solve the four acceleration equations with shift H and slope -L."""
    P, Q, R, S, T, U = [
        (1 + 0 * H) / (b - a) ** 2 for i, a in enumerate(X) for b in X[i + 1 :]
    ]
    pf = P * U - Q * T + R * S
    A = [[0, -U, T, -S], [U, 0, -R, Q], [-T, R, 0, -P], [S, -Q, P, 0]]
    return [sum(x * (H - L * u) for x, u in zip(v, X)) / pf for v in A]


# Half shear. Compute the three Cartesian columns before division by
# the determinant of the moving basis. The column with unit derivative
# in the limiting direction has a separate squared metric weight.
def det(P, B, D):
    return sum(
        (1 if (j - i) % 3 == 1 else -1) * P[i] * B[j] * D[k]
        for i, j, k in permutations(range(3))
    )


def expand(N, T, P, Z, M, B, D, v, masses):
    x = [i * one31 for i in v]
    masses = [M * mu for mu in masses]
    force = [
        sum(
            (1 if j > i else -1) * masses[j] / (x[j] - x[i]) ** 2
            for j in range(4)
            if i != j
        )
        for i in range(4)
    ]
    lam = (force[0] - force[1]) / x[1]
    assert all(force[i] - force[0] + lam * x[i] == 0 for i in range(4))
    trow = [zero31, zero31, D, T]
    # store the third column divided by gamma, so the squared norm uses Z
    q = [
        [[x[i], zero31, zero31] for i in range(4)],
        [[B * trow[i], P * x[i] + trow[i], x[i]] for i in range(4)],
    ]
    ratio = {(i, j): [one31] for i in range(4) for j in range(i)}
    scale = {a: [one31] for a in ratio}
    out = {}
    for n in range(1, N + 1):
        A = [[zero31, zero31, zero31] for i in range(4)]
        for i, j in ratio:
            v = [[(u[j][k] - u[i][k]) * one31 for u in q] for k in range(3)]
            R2, H = ratio[i, j], scale[i, j]
            R2.append(
                sum(
                    (Z if k == 2 else 1) * v[k][a] * v[k][n - a]
                    for k in range(3)
                    for a in range(n + 1)
                )
                / (x[i] - x[j]) ** 2
            )
            H.append(
                -sum((2 * n + a) * R2[a] * H[n - a] for a in range(1, n + 1)) / (2 * n)
            )
            F = [
                sum(H[n - a] * c[a] for a in range(n + 1)) / (x[i] - x[j]) ** 3
                for c in v
            ]
            for k in range(3):
                A[i][k] += masses[j] * F[k]
                A[j][k] -= masses[i] * F[k]
        q.append(
            [
                [
                    (A[i][k] + lam * (2 - n * (n - 1)) * q[n][i][k] / 2) / (n * (n + 1))
                    for k in range(3)
                ]
                for i in range(4)
            ]
        )
        cols = [[[a[i][k] - a[0][k] for i in range(1, 4)] for a in q] for k in range(3)]
        out[n + 2] = sum(
            det(cols[0][j], cols[1][step], cols[2][n + 2 - j - step])
            for j in range(n + 1)
            for step in range(1, n + 2 - j)
        )
    return out


def screen(q, N=10):
    assert q == 31
    X = (0, 2, 3, 6)
    x = [a * one31 for a in X]

    def moment(W, T, Z, i, j):
        F = [
            sum(
                (1 if k > label else -1)
                * W[k]
                / (x[k] - x[label]) ** 2
                * ((T[k] - T[label]) / (x[k] - x[label])) ** i
                * ((Z[k] - Z[label]) / (x[k] - x[label])) ** j
                for k in range(4)
                if k != label
            )
            for label in range(4)
        ]
        a = (F[1] - F[0]) / 2
        b = F[2] - F[0] - a * 3
        y = F[3] - F[0] - a * 6
        return a, b, y - t31 * b

    G = [zero31, zero31, one31, t31]
    E = [zero31, zero31, zero31, one31]
    A = weights(X, one31, zero31)
    B = weights(X, zero31, one31)
    H = -moment(B, G, E, 1, 0)[2]
    L = moment(A, G, E, 1, 0)[2]
    assert H.gcd(L).is_constant()
    D = t31 * (t31 - 2) * (t31 - 4)
    W = weights(X, H, L)
    c = -moment(W, G, E, 2, 0)[2] / D
    e = m31 * c**3 * D
    T = [c * a for a in G]
    Z = [e * a for a in E]

    def obs(i, j):
        a, b, k = moment([m31 * a for a in W], T, Z, i, j)
        r = a, b / c, k / e
        for n, pol in zip((0, 1, 3), r):
            d = 1 + i + j * 3 - n
            if d < 0:
                assert not pol
            else:
                assert pol.degrees()[0] <= 2 * d and pol.degrees()[1] <= d
        return r

    assert obs(0, 0) == (-m31 * L, zero31, zero31)
    assert not obs(1, 0)[2] and obs(2, 0)[2] == -one31
    for i in range(8):
        for j in range(1 + (7 - i) // 3):
            obs(i, j)
    rate = m31 * L
    d, n, _ = obs(1, 0)
    n = -n
    k = -obs(0, 1)[2]
    f = obs(3, 0)[2]
    v = obs(4, 0)[2]
    pitch = (-48 * n + 3 * k + 40 * f) / 120
    height = (
        -1860 * rate * n
        + 160 * rate * k
        + 88 * n * n
        + 44 * n * k
        - 7 * k * k
        - 1600 * rate * f
        + 1600 * n * f
        + 4800 * d
        + 4800 * f * f
        + 7200 * v
    ) / 1200
    data = dict(
        v=X,
        T=2 * c * t31,
        P=2 * pitch,
        Z=height,
        M=m31,
        D=2 * c,
        B=one31 / 2,
        masses=W,
    )
    row = expand(N - 2, **data)
    assert not any(row[j] for j in range(4, 8))
    tables = {}
    for n in range(8, N + 1):
        F = row[n] / (4 * c * e)
        assert F.degrees()[0] <= 2 * (n - 5) and F.degrees()[1] <= n - 5
        tables[n] = {(k[0], k[1]): int(a) for k, a in F.to_dict().items()}
    return H, L, c, W, pitch, height, tables


def shifts(F, dx, dy):
    return (
        (n, i, j)
        for n in F
        for i in range(dx - 2 * (n - 5) + 1)
        for j in range(dy - (n - 5) + 1)
    )


def gridRank(F, q, dx=15, dy=12):
    rows = []
    for n, i, j in shifts(F, dx, dy):
        row = [0] * ((dx + 1) * (dy + 1))
        for (a, b), val in F[n].items():
            row[(a + i) * (dy + 1) + (b + j)] = val
        rows.append(row)
    return len(rows), nmod_mat(rows, q).rank()


if __name__ == "__main__":
    H, L, c, W, _, _, volumes = screen(31)
    print("At 31, H =", H, "L =", L, "c =", c)
    print("Central column", W)
    size, rank = gridRank(volumes, 31)
    assert (size, rank) == (220, 208)
    print("Half shear:", size, "rows, 208 columns, rank", rank)


# Zero shear. Generate universal identities over the rationals in the
# basis X,Y,MY. There is one variable per moment coordinate. No table
# of coefficients is needed as input.
def projected(N=10):
    names = ["y", "z", "a", "r", "w", "l"]
    moments = [
        (i, j)
        for j in range(5)
        for i in range(9 - 2 * j)
        if (i, j) not in [(0, 0), (1, 0)]
    ]
    names += [f"{c}{i}{j}" for i, j in moments for c in "XYZ"]
    context = fmpq_mpoly_ctx.get(names)
    v = dict(zip(names, context.gens()))
    y, z, a, r, w, rate = context.gens()[:6]
    zero = 0 * y
    one = 1 + zero
    B = {(i, j): [v[f"{c}{i}{j}"] for c in "XYZ"] for i, j in moments}
    B[(0, 0)] = [-rate, zero, zero]
    B[(1, 0)] = [zero, zero, one]
    B[(2, 0)][2] = zero
    seen = set()

    def pull(p):
        f = [{} for k in range(3)]
        for exp, c in p.to_dict().items():
            H = exp[:2]
            seen.add(H)
            for k, Q in enumerate(B[H]):
                for m, b in Q.to_dict().items():
                    g = (0, 0) + tuple(i + j for i, j in zip(m[2:], exp[2:]))
                    f[k][g] = f[k].get(g, 0) + c * b
        return [context.from_dict(d) for d in f]

    x = [one, zero, zero]
    o = [zero] * 3
    Y = [zero, one, zero]
    col = [[x, o], [o, Y], [o, x]]
    D = [x[:2], [zero, y], [zero, one]]
    q = [one]
    inv = [one]
    result = {}
    for n in range(1, N - 1):
        q.append(
            sum(
                p * sum(F[k] * F[n - k] for k in range(n + 1))
                for p, F in zip((1, r, w), D)
            )
        )
        inv.append(
            -sum((2 * n + i) * q[i] * inv[n - i] for i in range(1, n + 1)) / (2 * n)
        )
        for u, F in zip(col, D):
            f = pull(sum(F[n - i] * inv[i] for i in range(n + 1)))
            L = [
                (t + (1 - n * (n - 1) // 2) * rate * j) * a / (n * (n + 1))
                for t, j in zip(f, u[n])
            ]
            u.append(L)
            F.append(L[0] + y * L[1] + z * L[2])
        m = n + 2
        result[m] = sum(
            (1 if (j - i) % 3 == 1 else -1)
            * col[0][k][i]
            * col[1][s][j]
            * col[2][m - k - s][g]
            for i, j, g in permutations(range(3))
            for k in range(m - 1)
            for s in range(1, m - k)
        )
    return result, v, seen


def extract():
    """Strip the common powers and retain a list of moment names per term."""
    data, order, seen = projected()
    # Weight eight may occur before the last determinant cancellation.
    assert all(i + 2 * j <= 8 for i, j in seen)
    tables = {}
    for n, row in data.items():
        if n < 6:
            continue
        z = row.to_dict()
        d = lcm(*(int(c.q) for c in z.values()))
        assert gcd(*(int(c * d) for c in z.values())) == 1
        terms = {}
        for exp, c in z.items():
            a, r, w = exp[2:5]
            assert a % 2 == n % 2 and min(r, a) >= 1 and a + 2 * r + 2 * w + 2 == n
            names = tuple(s for s, k in zip(list(order)[5:], exp[5:]) for _ in range(k))
            assert all(k == "l" or int(k[1]) + 2 * int(k[2]) <= 7 for k in names)
            assert sum(map(high, names)) < r
            assert int(c * d) == c * d
            terms.setdefault((r - 1, w), []).append((int(c * d), names))
        tables[n] = terms
        print("Order", n, "multiplier", d, "terms", len(z))
    return tables


def high(name):
    return name != "l" and int(name[1]) + int(name[2]) >= 3


C = nmod_mpoly_ctx.get(["t", "h"], 67)
t, h = C.gens()
one = 1 + 0 * t
zero = 0 * t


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


def diagram(swap, Tau, y, rate):
    T, W = (zero, zero, Tau, one), (zero, zero, -one, zero)
    if not swap:
        T, W = (zero, zero, one, Tau), (zero, zero, zero, one)
    return moment(weights(X, y, rate), T, W)


def form(q, V):
    def read(k, r, F):
        return sum(
            c * q ** (k - sum(map(high, keys))) * prod(V[a] for a in keys)
            for c, keys in F
        )

    rows = {
        n: {(k, r): read(k, r, F) for (k, r), F in t.items()} for n, t in tables.items()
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
    rate = -R(0, 0)[0]
    U, V, P = R(1, 0)
    K = R(2, 0)[2]
    Cp = 24 * (R(0, 1)[2] - rate) - 94 * V
    N = 35 * R(2, 0)[1] - 24 * (U + R(1, 1)[2])
    return P, K, Cp, N, 2 * P * N + K * Cp


def compute(R, d, p, q, lead, rat):
    rate = -R(0, 0)[0]
    U, V, P = R(1, 0)
    alpha = d * U - rate * p

    @cache
    def base(i, j):
        if not i + j:
            return -rate, zero, zero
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
        f: new(int(f[1]), int(f[2]))["XYZ".index(f[0])] if f != "l" else rate
        for f in labels
    }
    return form(q, vv)


def general(swap=False, Tau=t, y=h, rate=one):
    R = diagram(swap, Tau, y, rate)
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

        def rat(j, z):
            return z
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
    return [int(k(0, 0)) for k in [Cp, p, short, long]]


# The three rectangular polynomials must imply the stated univariate
# condition even for simultaneous zeros in extension fields.
def solve(box, G, target):
    d, e = box

    def family():
        for k, v in enumerate(G):
            r, s = v.degrees()
            for i in range(d - r + 1):
                for j in range(e - s + 1):
                    if k > 0 and i >= 3 and j >= 2:
                        continue
                    yield k, i, j

    J = list(family())
    acc = [[(i, j, int(v)) for (i, j), v in u.to_dict().items()] for u in G]
    rows = (d + 1) * (e + 1)
    A = nmod_mat(rows, len(J) + 1, 67)
    for p, (k, i, j) in enumerate(J):
        for a, b, c in acc[k]:
            A[(i + a) + (j + b) * (d + 1), p] = c
    for (a, b), value in target.to_dict().items():
        c = int(value)
        assert a <= d and b <= e
        A[a + b * (d + 1), len(J)] = c
    B, r = A.rref()
    print("box", box, rows, len(J), r, flush=True)
    res = [{} for k in G]
    j = 0
    for u in range(r):
        while j < len(J) and not B[u, j]:
            j += 1
        if j >= len(J):
            return None
        k, a, b = J[j]
        r0 = int(B[u, len(J)])
        if r0:
            res[k][(a, b)] = r0
        j += 1
    out = list(map(C.from_dict, res))
    assert sum(p * q for p, q in zip(G, out)) == target
    return out


if __name__ == "__main__":
    tables = extract()
    labels = {
        v
        for terms in tables.values()
        for group in terms.values()
        for _, names in group
        for v in names
    }
    triples = general()
    print("Degree pairs mod 67:", [f.degrees() for f in triples])
    target = (t * (t - 2) * (t - 4) * (t + 7)) ** 8
    witness = solve((51, 17), triples, target)
    assert witness is not None
    print(
        "Verified the polynomial identity. Multiplier term counts:",
        [len(f) for f in witness],
    )

    def restrict(s):
        return tuple(f.subs({0: s}) for f in triples)

    def common(rows):
        a, b, c = rows
        return a.gcd(b).gcd(c)

    assert common(general(False, t, one, zero)) == 1
    assert general(True, zero, one, zero)[0] != 0
    assert common(general(True, zero, h, one)) == h - 7
    for i, j, k in [(0, -8, 63), (2, 3, 17), (4, -8, 26), (-7, 23, 22), (None, 7, 65)]:
        if i is not None:
            assert common(restrict(i)) == h - j
        J, p, S, L = bad(i is None, i or 0, j)
        assert S == k
        print(
            "Direction",
            i if i is not None else "infinity",
            "shift",
            j,
            "J",
            J,
            "pitch",
            p,
            "short",
            S,
        )
    print("Both arithmetic checks passed.")

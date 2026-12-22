"""Direct particle test of the sign obstruction. The only use of the
symbolic construction is to retrieve predictions for the final comparison.
"""

from itertools import permutations, combinations
from flint import fmpq as R
from coherent import physical
from positive import jet, unpack


def det(*columns):
    return sum(
        (-1 if (j - i) % 3 == 2 else 1) * columns[0][i] * columns[1][j] * columns[2][k]
        for i, j, k in permutations(range(3))
    )


def rel(v):
    return tuple(x - v[0] for x in v[1:])


def solve(a, b):
    rows = [[*u, v] for u, v in zip(a, b)]
    for i in range(4):
        j = next(j for j in range(i, 4) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [q / rows[i][i] for q in rows[i]]
        for k in range(4):
            if k != i:
                rows[k] = [x - rows[k][i] * y for x, y in zip(rows[k], rows[i])]
    return [x[4] for x in rows]


def diagram(r, e, limit=False):
    x = [R(0), R(2), 2 * (1 + r), 2 * (2 + r)]
    t = [R(0), R(0), 2 * (1 - r * e), 2 * (1 - (r + 2) * e)]
    o = [R(0), R(0), -2 * r, -2 * (r + 2)]

    def col(j, k):
        return rel(
            [
                (x[j] - x[i])
                / abs(x[j] - x[i]) ** 3
                * ((t[j] - t[i]) / (x[j] - x[i])) ** k
                if i != j
                else R(0)
                for i in range(4)
            ]
        )

    if limit:
        t = o
    a, b = rel(x), rel(t)
    rows = list(zip(*(col(j, 0) for j in range(4)))) + [
        [det(a, b, col(j, 1)) for j in range(4)]
    ]
    m = solve(rows, [-v for v in a] + [R(0)])
    assert all(
        sum(q * l for q, l in zip(row, m)) == goal
        for row, goal in zip(rows, [-v for v in a] + [R(0)])
    )
    z = -sum(q * det(a, b, col(j, 2)) for j, q in enumerate(m))
    if limit or not e:
        assert m[0] == m[3] and m[1] == m[2]
        return m
    if abs(e) * (2 + r) == 1 or abs(e) * r == 1:
        assert any(not v for v in m)
        return m
    assert det(a, b, rel(o)) == -16 and z
    return x, t, m, z


def times(a, b, n):
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(n + 1)]


def expand(d, g, p, w, sign):
    x, t, m, den = d
    s = R(2 * sign)
    pts = [
        [[x[i], R(0), R(0)] for i in range(4)],
        [[t[i], s * (t[i] + p * x[i]), x[i]] for i in range(4)],
    ]
    factors = {(i, j): [R(1)] for i, j in combinations(range(4), 2)}
    for n in range(1, 7):
        fg = [[R(0) for k in range(3)] for i in range(4)]
        for (i, j), f in factors.items():
            v = [[q[j][k] - q[i][k] for q in pts] for k in range(3)]
            gap = x[j] - x[i]
            norm = [
                (a + b + w * c) / gap**2
                for a, b, c in zip(*(times(y, y, n) for y in v))
            ]
            cube = times(times(norm, norm, n), norm, n)
            f.append(R(0))
            f[n] = -times(times(f, f, n), cube, n)[n] / 2
            for k, z in enumerate(v):
                h = sum(z[a] * f[n - a] for a in range(n + 1)) / gap**3
                fg[i][k] += h * m[j]
                fg[j][k] -= h * m[i]
        pts.append(
            [
                [
                    g
                    * (fg[i][k] + (1 - n * (n - 1) // 2) * pts[n][i][k])
                    / (n * (n + 1))
                    for k in range(3)
                ]
                for i in range(4)
            ]
        )
    cols = [[rel([pt[k] for pt in u]) for u in pts] for k in range(3)]
    return [
        sum(
            det(cols[0][i], cols[1][j], cols[2][n - i - j])
            for i in range(n - 1)
            for j in range(1, n - i)
        )
        / (s * den * g)
        for n in range(2, 9)
    ]


def rat(q, r, e):
    def value(p):
        return sum(c * r ** int(i) * e ** int(j) for (i, j), c in p.to_dict().items())

    return value(q.n) / value(q.d)


def check():
    tbl = physical()
    PS, HW, VV = [unpack(tbl, L) for L in jet.eliminated()[:3]]
    count = changed = pos = outside = edges = 0
    for r in [
        R(i, j)
        for i, j in [
            (1, 500),
            (1, 8),
            (1, 4),
            (299, 700),
            (3, 7),
            (301, 700),
            (1, 2),
            (2, 3),
            (1, 1),
            (7, 5),
            (143, 100),
            (14318, 10000),
        ]
    ]:
        assert diagram(r, R(0), True) == diagram(r, R(0))
        for b in (1 / (r + 2), -1 / (r + 2), 1 / r, -1 / r):
            diagram(r, b)
        edges += 6
        for l in (R(1, 100), R(1, 2), R(999, 1000)):
            for e in (l / (r + 2), 1 / (r * l), -l / (r + 2), -1 / (r * l)):
                d = diagram(r, e)
                good = all(k > 0 for k in d[2])
                if good:
                    pos += 1
                else:
                    outside += 1

                def val(L, g):
                    return sum(rat(x, r, e) * g**i for i, x in enumerate(L))

                for g in [1 / (6 * r), -1 / (6 * r), R(-7, 5), R(3, 10)]:
                    sign = 1 if g * e > 0 else -1
                    p, w, v = [val(L, g) for L in (PS, HW, VV)]
                    rows = expand(d, g, p, w, sign)
                    assert rows[:-1] == [0] * 6 and rows[-1] == v, (
                        r,
                        e,
                        g,
                        rows,
                        p,
                        w,
                        v,
                    )
                    assert w < 0 or v * g > 0, (r, e, g, w, v)
                    if g == R(3, 10):
                        assert expand(d, g, p + 1, w, sign)[4] == 2
                        assert expand(d, g, p, w + 1, sign)[5] == -R(1, 8)
                        changed += 2
                    count += 1
    print(
        "half sign direct",
        count,
        "positive diagrams",
        pos,
        "mixed",
        outside,
        "altered",
        changed,
        "paired or boundary",
        edges,
    )


if __name__ == "__main__":
    check()

"""Reproduce Sections 9-13 of Four escapes and a turning plane.

Run python3 rank.py with python-flint 0.9.0. No project imports or file
access. The Lean proof verifies the required identities separately.
"""

from flint import fmpq_mpoly_ctx, fmpq as Q
from math import gcd, lcm
from flint import nmod_mat, fmpq_mat

C = fmpq_mpoly_ctx.get(["k", "n", "w", "b", "A", "D", "B", "L", "E"])
k, n, w, b, A, D, B, L, E = C.gens()
O, I = k * 0, k * 0 + 1
amplitudes = [b, A, D, B, L, E]
CC = fmpq_mpoly_ctx.get(["k", "n", "w"])


def coeffs(p):
    rows = [{} for _ in amplitudes]
    for c, v in p.to_dict().items():
        assert sum(c[3:]) == 1, (p, c, v)
        rows[c[3:].index(1)][c[:3]] = v
    return [CC.from_dict(r) for r in rows]


def conv(v, u, i):
    return sum((v[j] * u[i - j] for j in range(i + 1)), O)


def chain(v, u, i):
    """Convolution of two factors with zero constant term."""
    return sum((v[j] * u[i - j] for j in range(1, i)), O)


def rows(last):
    # W=aX+yY+hZ, (U,V) and (F,J) are the two transverse components
    # of the r derivatives of the first and last columns. H,T store
    # x*(F,J)-z*(U,V). Derivatives start with both orders zero.
    x = [I, O]
    z = [O, I]
    a = [O, O]
    y = [O, I]
    h = [O, O]
    U = [O, O]
    V = [O, O]
    F = [O, O]
    J = [O, O]
    f = [I]
    g = [I]
    rhs = [I]
    yy = [O]
    yh = [O]
    hh = [O]
    My = [O]
    Mh = [O]
    R = [O]
    S = [O]
    gR = [O]
    gS = [O]
    H = [O]
    T = [O]
    Xf = [O]
    Zf = [O]
    for i in range(1, last):
        rhs.append(conv(x, x, i) + w * conv(z, z, i))
        for out, j in [(f, 3), (g, 5)]:
            out.append(
                -sum(
                    (2 * (i - r) + j * r) * rhs[r] * out[i - r] for r in range(1, i + 1)
                )
                / (2 * i)
            )
        yy.append(conv(y, y, i))
        yh.append(conv(y, h, i))
        hh.append(conv(h, h, i))
        My.append(-n * h[i])
        Mh.append(y[i] - k * h[i])
        tx = 1 - i * (i - 1) * Q(1, 2)
        d = i * (i + 1)
        x.append((tx * x[i] - conv(x, f, i)) / d)
        z.append((tx * z[i] - conv(z, f, i)) / d)
        a.append((tx * a[i] - conv(a, f, i) + b * conv(h, f, i)) / d)
        y.append((tx * y[i] + conv(My, f, i)) / d)
        h.append((tx * h[i] + conv(Mh, f, i)) / d)
        R.append(
            conv(a, My, i)
            + (A * yy[i] + 2 * B * yh[i] + L * hh[i]) / 2
            - n * (conv(x, V, i) + w * conv(z, J, i))
        )
        S.append(
            conv(a, Mh, i)
            + (2 * D * yh[i] + E * hh[i]) / 2
            + conv(x, U, i)
            + w * conv(z, F, i)
            - k * (conv(x, V, i) + w * conv(z, J, i))
        )
        gR.append(conv(g, R, i))
        gS.append(conv(g, S, i))
        for d1, d2, d3 in [(U, V, x), (F, J, z)]:
            d1.append((tx * d1[i] - n * conv(f, d2, i) - 3 * conv(d3, gR, i)) / d)
            d2.append(
                (tx * d2[i] + conv(f, d1, i) - k * conv(f, d2, i) - 3 * conv(d3, gS, i))
                / d
            )
        H.append(conv(x, F, i) - conv(z, U, i))
        T.append(conv(x, J, i) - conv(z, V, i))
    return {i: coeffs(chain(y, T, i) - chain(h, H, i)) for i in range(5, last + 1)}


def reduced(raw):
    """Compute the projected rows and check the three pivots of Section 10."""
    a, b, c = CC.gens()
    S = 66528
    vec = [
        (S, 0, 0),
        (0, S, 0),
        (0, 97020, 0),
        (10080, 16800 * a + 29442, 15120),
        (
            10416 - 6168 * a,
            19816 * a * a + 20065 * a - 112794 * b - 41580 * c - 17453,
            8568 * a + 15624,
        ),
        (0, 0, S),
    ]
    out = {}
    for i in range(6, 24):
        if i < 9:
            j = i - 4
            assert raw[i][j] and raw[i][j].total_degree() == 0
            assert not any(raw[i][j + 1 : 5])
        projected = [sum(p * u[j] for p, u in zip(raw[i], vec)) for j in range(3)]
        if i < 9:
            assert not any(projected)
            continue
        row = {
            (j, *power): q
            for j, p in enumerate(projected)
            for power, q in p.to_dict().items()
        }
        assert all((1, 0, 1)[j] + x + 2 * y + 2 * z <= i - 6 for j, x, y, z in row)
        factor = lcm(*(int(v.q) for v in row.values()))
        ints = {k: int(v * factor) for k, v in row.items()}
        divisor = gcd(*ints.values())
        out[i] = {k: v // divisor for k, v in ints.items()}
    return out


def powers(m):
    for a in range(m + 1):
        for b in range((m - a) // 2 + 1):
            for c in range((m - a - 2 * b) // 2 + 1):
                yield a, b, c


def nulls(j, i, a, d):
    if a > 0:
        return 0, 0, 0
    v = [0, 24, 333][j]
    if d > 0:
        return 0, 0, -1665 * v * (-5) ** i if d == 1 else 0
    return (
        [0, -24, 25][j],
        v * (-5) ** i,
        ([-11988, 15944, 0][j] - 666 * i * v) * (-5) ** i,
    )


def rank(data):
    slots = [(j, *e) for j, h in enumerate([1, 0, 1]) for e in powers(17 - h)]
    assert len(slots) == 900
    pos = {e: j for j, e in enumerate(slots)}
    seeds = [pos[e] for e in [(0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0)]]
    roots = [nulls(*e) for e in slots]
    assert fmpq_mat([list(roots[j]) for j in seeds]).det() == -41430528
    M = nmod_mat(963, 900, 31)
    row = 0
    for n, coeffs in data.items():
        for u, v, t in powers(23 - n):
            totals = [0, 0, 0]
            for (j, i, a, d), q in coeffs.items():
                col = pos[j, i + u, a + v, d + t]
                M[row, col] = q % 31
                for h, val in enumerate(roots[col]):
                    totals[h] += q * val
            assert totals == [0] * 3
            row += 1
    assert row == 960
    for j, r in enumerate(seeds):
        M[960 + j, r] = 1
    assert M.rank() == 900
    print("Three pivots and", sum(map(len, data.values())), "reduced entries checked.")
    print("Rank 900 with pins modulo 31. Rank 897 over the rationals before pinning.")


def vertical(raw):
    H = []
    for t, j in enumerate([7, 9, 11, 13]):
        H.append([raw[j][c].to_dict().get((0, 0, t), Q(0)) for c in [0, 3, 5]])
        g = Q(1)
        for i in range(t + 2):
            g *= Q(-3 - 2 * i, 2 + 2 * i)
        e = 2 * t + 4
        H[-1].append(-g * (t + 1) * (t + 2) / (e * (e + 1) * (e + 2)))
    det = fmpq_mat(H).det()
    assert det == Q(15133, 13536165227397120000)
    print("Vertical determinant", det)
    a, n, _ = CC.gens()
    # The ray with the two first w-leading coefficients zero
    x = [-2400, 0, 0, 105, 6833 * a / 14 + Q(217, 2), 2062]
    assert all(sum(v * z for v, z in zip(r, [x[0], x[3], x[5]])) == 0 for r in H[:2])
    y = [sum(v * z for v, z in zip(raw[j], x)) for j in (8, 9)]
    assert y[0] == 0 and y[1]
    target = 115462928 * n - 22903985 * a * a - 9515276 * a - 1510523
    assert y[1] * target(0, 0, 0) == target * y[1](0, 0, 0)
    print("Ray and ninth equation checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute.")
    raw = rows(23)
    rank(reduced(raw))
    vertical(raw)

import half
from flint import nmod_mat


def rows(q, u):
    H, L, c, W, pitch, height, F = half.screen(q, (0, 2, u, u + 2))
    t = half.t
    assert c.subs({0: 1}) == 0 and c.degrees()[0] == 1
    divided = {}
    for n, R in F.items():
        r = n - 5
        new = {}
        for j in range(r + 1):
            a = sum(b * t**i for (i, k), b in R.items() if k == j)
            a = a / c ** (r - j)
            assert a.degrees()[0] <= r + j
            for p, b in a.to_dict().items():
                new[(p[0], j)] = int(b)
        divided[r] = new
    return divided


def count(F, p, D=11, J=11):
    basis = {(i, j) for j in range(J + 1) for i in range(D + j + 1)}
    colindex = {a: i for i, a in enumerate(sorted(basis))}
    matrix = []
    for r, row in F.items():
        for j in range(J - r + 1):
            for i in range(D + j - r + 1):
                z = [0] * len(basis)
                for (a, b), k in row.items():
                    z[colindex[(a + i, b + j)]] = k
                matrix.append(z)
    return len(matrix), len(basis), nmod_mat(matrix, p).rank()


if __name__ == "__main__":
    for q, u in [(31, 4), (37, 3), (67, 3), (67, 4), (67, 5)]:
        try:
            F = rows(q, u)
            print(
                q,
                u,
                [
                    (D, J, *count(F, q, D, J))
                    for (D, J) in [
                        (11, 11),
                        (12, 13),
                        (13, 12),
                        (14, 11),
                        (14, 12),
                        (15, 12),
                    ]
                ],
            )
        except Exception as e:
            print(e)


def rectangular(F, p, D=15, J=12, shift=False):
    from math import comb

    basis = {(i, j) for j in range(J + 1) for i in range(D + 1)}
    colindex = {a: i for i, a in enumerate(sorted(basis))}
    matrix = []
    for r, row in F.items():
        for j in range(J - r + 1):
            for i in range(D - 2 * r + 1):
                z = [0] * len(basis)
                for (a, b), k in row.items():
                    z[colindex[(a + i, b + j)]] = k
                matrix.append(z)
    rank = nmod_mat(matrix, p).rank()
    free = []
    for i, j in [(0, 0), (0, J), (D, J), (D, 0)]:
        z = [0] * len(basis)
        if shift:
            for l in range(i + 1):
                z[colindex[(l, j)]] = comb(i, l) * (-1) ** (i - l)
        else:
            z[colindex[(i, j)]] = 1
        free.append(nmod_mat(matrix + [z], p).rank() == rank)
    return len(matrix), len(basis), rank, free

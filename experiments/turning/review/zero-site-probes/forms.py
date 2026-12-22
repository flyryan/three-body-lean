"""Derive the first four relevant identities in the X,Y,MY basis for zero shear."""

from flint import fmpq_mpoly_ctx, fmpq
from itertools import permutations


def projected(N=10, reduce=True):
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
    y, z, a, r, w, l = context.gens()[:6]
    zero = 0 * y
    one = 1 + zero
    B = {(i, j): [v[f"{c}{i}{j}"] for c in "XYZ"] for i, j in moments}
    B[(0, 0)] = [-l, zero, zero]
    B[(1, 0)] = [zero, zero, one]
    if reduce:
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
                (t + (1 - n * (n - 1) // 2) * l * j) * a / (n * (n + 1))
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


if __name__ == "__main__":
    f, v, S = projected()
    print(sorted(S))
    for n, p in f.items():
        print(n, len(p), p if n <= 8 else sorted(set(e[2:5] for e in p.to_dict())))
        if n >= 9:
            print(" ".join(k for k, d in zip(v, p.degrees()) if d > 0))

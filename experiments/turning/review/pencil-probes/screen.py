"""Private specialization trial for central velocity pencils. Inexact as a proof.
Variables t = last deformation, p = pitch, z = squared axial offset,
m = signed scale, h = central acceleration shift. Time unit fixes lambda = 1.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ridge-probes"))
import jets
from flint import nmod_mpoly_ctx


def ring(prime):
    global prime0, C, t, p, z, m, h, e, one, zero
    prime0 = prime
    C = nmod_mpoly_ctx.get(["t", "p", "z", "m", "h", "e"], prime)
    t, p, z, m, h, e = C.gens()
    jets.one = one = 1 + 0 * t
    jets.zero = zero = 0 * t


def weights(X, H, L):
    P, Q, R, S, T, U = [one / (b - a) ** 2 for i, a in enumerate(X) for b in X[i + 1 :]]
    pf = P * U - Q * T + R * S
    A = [[0, -U, T, -S], [U, 0, -R, Q], [-T, R, 0, -P], [S, -Q, P, 0]]
    return [sum(x * (H - L * u) for x, u in zip(v, X)) / pf for v in A]


def screen(q, N=10):
    ring(q)
    X = (0, 2, 3, 6)
    x = [a * one for a in X]

    def moment(W, T, Z, i, j):
        F = [
            sum(
                (1 if k > l else -1)
                * W[k]
                / (x[k] - x[l]) ** 2
                * ((T[k] - T[l]) / (x[k] - x[l])) ** i
                * ((Z[k] - Z[l]) / (x[k] - x[l])) ** j
                for k in range(4)
                if k != l
            )
            for l in range(4)
        ]
        a = (F[1] - F[0]) / 2
        b = F[2] - F[0] - a * 3
        y = F[3] - F[0] - a * 6
        return a, b, y - t * b

    G = [zero, zero, one, t]
    E = [zero, zero, zero, one]
    A = weights(X, one, zero)
    B = weights(X, zero, one)
    H = -moment(B, G, E, 1, 0)[2]
    L = moment(A, G, E, 1, 0)[2]
    assert H.gcd(L).is_constant()
    D = t * (t - 2) * (t - 4)
    W = weights(X, H, L)
    c = -moment(W, G, E, 2, 0)[2] / D
    e = m * c**3 * D
    T = [c * a for a in G]
    Z = [e * a for a in E]

    def obs(i, j):
        a, b, k = moment([m * a for a in W], T, Z, i, j)
        r = a, b / c, k / e
        for n, pol in zip((0, 1, 3), r):
            d = 1 + i + j * 3 - n
            if d < 0:
                assert not pol
            else:
                assert pol.degrees()[0] <= 2 * d and pol.degrees()[3] <= d
        return r

    assert obs(0, 0) == (-m * L, zero, zero)
    assert not obs(1, 0)[2] and obs(2, 0)[2] == -one
    for i in range(8):
        for j in range(1 + (7 - i) // 3):
            obs(i, j)
    l = m * L
    d, n, _ = obs(1, 0)
    n = -n
    k = -obs(0, 1)[2]
    f = obs(3, 0)[2]
    v = obs(4, 0)[2]
    pitch = (-48 * n + 3 * k + 40 * f) / 120
    height = (
        -1860 * l * n
        + 160 * l * k
        + 88 * n * n
        + 44 * n * k
        - 7 * k * k
        - 1600 * l * f
        + 1600 * n * f
        + 4800 * d
        + 4800 * f * f
        + 7200 * v
    ) / 1200
    data = dict(
        v=X,
        T=2 * c * t,
        P=2 * pitch,
        Z=height,
        M=m,
        R=one,
        D=2 * c,
        B=one / 2,
        masses=W,
    )
    row = jets.expand(N - 2, **data)
    assert not any(row[j] for j in range(4, 8))
    tables = {}
    for n in range(8, N + 1):
        F = row[n] / (4 * c * e)
        assert F.degrees()[0] <= 2 * (n - 5) and F.degrees()[3] <= n - 5
        tables[n] = {(k[0], k[3]): int(a) for k, a in F.to_dict().items()}
    return H, L, c, W, pitch, height, tables


def shifts(F, dx, dy):
    return (
        (n, i, j)
        for n in F
        for i in range(dx - 2 * (n - 5) + 1)
        for j in range(dy - (n - 5) + 1)
    )


def gridRank(F, q, dx=15, dy=12):
    from flint import nmod_mat

    rows = []
    for n, i, j in shifts(F, dx, dy):
        row = [0] * ((dx + 1) * (dy + 1))
        for (a, b), val in F[n].items():
            row[(a + i) * (dy + 1) + (b + j)] = val
        rows.append(row)
    return len(rows), nmod_mat(rows, q).rank()


def check(q):
    H, L, c, W, pitch, height, F = screen(q)
    print(f"p={q} H={H} L={L} c={c}")
    print("mass family", W)
    assert len(F) == 3 and gridRank(F, q) == (220, 208)
    print(
        "shifted volumes", tuple(len(v) for v in F.values()), "rank 208 of 220 by 208"
    )
    for n in F:
        rest = {i: r for i, r in F.items() if i != n}
        assert gridRank(rest, q)[1] < 208
    for a in range(5, 10):
        for b in range(1, 7):
            # Force a simultaneous zero in an otherwise unaltered system.
            bad = {}
            for n, r in F.items():
                v = sum(
                    coef * pow(a, i, q) * pow(b, j, q) for (i, j), coef in r.items()
                )
                bad[n] = {**r, (0, 0): (r.get((0, 0), 0) - v) % q}
            assert gridRank(bad, q)[1] < 208
    print("Rejected 3 missing-order and 30 imposed-root controls.")


if __name__ == "__main__":
    check(31)
    check(67)

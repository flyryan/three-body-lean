"""Exact stress tests for the ordered gap and threshold results.

The polynomial in trial() is a deliberately constructed control with vertical
components and a repeated diagonal, not a computed equation of the bad sites.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product

tally = Counter()


def force(a, b, c, m):
    # Work in absolute coordinates, with a nonzero translation.
    X = (1, 1 + a, 1 + a + b, 1 + a + b + c)
    U = [0] * 4
    for i in range(4):
        for j in range(i):
            z = X[i] - X[j]
            U[j] += m[i] * z / abs(z) ** 3
            U[i] -= m[j] * z / abs(z) ** 3
    assert not sum(u * k for u, k in zip(U, m))
    return U


def coeff(a, b, c):
    S = a + b + c
    return S * (1 / a**2 - 1 / (a + b) ** 2) + b / S**2, S / b**2 - b / a**2 - b / (
        b + c
    ) ** 2


def affine(a, b, c, f):
    return len({(v - u) / d for u, v, d in zip(f[1:], f, (a, b, c))}) == 1


def quintic(t):
    return 2 + t * (5 + t * (4 - t * (1 + t * (2 + t))))


def split(a, b):
    return 1 / a**2 + 1 / (a + b) ** 2 - 1 / (2 * a + b) ** 2, 1 / a**2 - 1 / (
        a + b
    ) ** 2 + 1 / b**2


def test_threshold():
    lo, hi = Q(1431831618, 10**9), Q(1431831619, 10**9)
    assert quintic(lo) > 0 > quintic(hi)
    for _ in range(42):
        mid = (lo + hi) / 2
        if quintic(mid) > 0:
            lo = mid
        else:
            hi = mid
    scales = list(map(Q, range(1, 8))) + [lo, hi, Q(1, 43), Q(3, 2)]
    ms = [
        (1, 0, 0, 0),
        (0, 1, 0, 0),
        (0, 0, 1, 0),
        (0, 0, 0, 1),
        (1, 5, 5, 1),
        (7, 4, 6, 8),
        (-1, 3, 0, -2),
    ]
    for a, b, c in product(scales, repeat=3):
        S = a + b + c
        d = max(a, c)
        L, G = coeff(a, b, c)
        R, H = coeff(c, b, a)
        M = coeff(d, b, d)[1]
        assert min(L, R) > 0 and M >= max(G, H)
        assert (G == M or H == M) == (a == c)
        assert d * (1 + b / d) ** 2 * (b / d) ** 2 * M == quintic(b / d)
        I, O = split(a, b)
        assert O > I > 0
        for m in ms:
            w, x, y, z = m
            f = force(a, b, c, m)
            r = S * (f[1] - f[2]) - b * (f[0] - f[3])
            assert r == G * x + H * y - L * w - R * z
            tally["Newton rows"] += 1
            if a == c:
                t = f[0] + f[3] - f[1] - f[2]
                assert t == I * (w - z) - O * (y - x)
                assert affine(a, b, c, f) == (r == 0 and t == 0)
                tally["symmetric"] += 1
            if min(m) > 0 and M <= 0:
                assert r < 0 and not affine(a, b, c, f)
                tally["excluded"] += 1
        # Choose a unit test vector detecting a reversed sign in each term.
        for m, x in zip(ms[:4], (-L, G, H, -R)):
            if x != 0:
                f = force(a, b, c, m)
                assert S * (f[1] - f[2]) - b * (f[0] - f[3]) != -x
                tally["wrong signed coefficients"] += 1
    for a, q in product(
        scales, [lo, hi, Q(1, 8), Q(7, 5), Q(8, 7), Q(1001, 1000), Q(1)]
    ):
        b = q * a
        N, M = coeff(a, b, a)
        I, O = split(a, b)
        if M <= 0:
            assert q == hi
            continue
        cap = min(M / O, N / I)
        for j in range(2, 17):
            t = cap / j
            m = (M - t * O, N + t * I, N - t * I, M + t * O)
            assert min(m) > 0
            if len(set(m)) != 4:
                continue
            assert affine(a, b, a, force(a, b, a, m))
            for i in range(4):
                changed = list(m)
                changed[i] += cap / 100000
                assert not affine(a, b, a, force(a, b, a, changed))
                tally["wrong single masses"] += 1
            tally["distinct central"] += 1
        assert min(M - cap * O, N - cap * I) == 0


def trial(x, y):
    return (x - 2) * (x - 5) * (y - 8) * (y * y - 3 * x * y + 2) * (x * y + 7)


def fake(x, y):
    return (y - x - 2) ** 3 * trial(x, y)


def test_residual():
    assert fake(3, 6) != 0
    for n in (3, 4, 7, 9, 15):
        for d in (abs(trial(n, n + 2)) + 1, abs(trial(n, n + 2)) + 24):
            # Arbitrarily large composite moduli, and negative presentations.
            xs = [Q(n + i * d) for i in range(5)] + [
                Q(n + i * d, 1 + j * d) for i in range(-5, 6) for j in (-3, 1, 7)
            ]
            for x, y in product(xs, repeat=2):
                k = Q(trial(x, y + 2))
                assert k.numerator % d != 0
                assert (fake(x, y + 2) == 0) == (x == y)
                tally["congruence"] += 1
    for a_set, b_set, c_set in [
        (range(1, 5), range(1, 40), range(1, 6)),
        (range(1, 42), range(1, 5), range(1, 12)),
        (range(1, 4), range(1, 9), range(1, 55)),
    ]:
        n = 0
        for a, b, c in product(a_set, b_set, c_set):
            d = min(a, c)
            x = 2 + Q(2 * b, d)
            y = x + Q(2 * max(a, c), d)
            if fake(x, y) == 0:
                n += 1
            if a == c:
                assert fake(x, y) == 0
            tally["mixed gap lists"] += 1
        assert n <= 10 * (
            len(a_set) * len(b_set)
            + len(b_set) * len(c_set)
            + 2 * len(a_set) * len(c_set)
        )


def test_assignments():
    for h, k in ((1, 10), (2, 7), (3, 4), (4, 3), (6, 2), (10, 1)):
        total = 0
        for a, b, c in product(map(Q, range(1, k + 1)), repeat=3):
            rows = [
                force(a, b, c, tuple(int(x == y) for x in range(4))) for y in range(4)
            ]
            constraints = [
                tuple(
                    (row[i] - row[i + 1]) / (a, b, c)[i] - (row[0] - row[1]) / a
                    for row in rows
                )
                for i in (1, 2)
            ]
            permitted = set()
            symmetric = 0
            for m in product(range(1, h + 1), repeat=4):
                w, x, y, z = m
                if w == z and x == y:
                    symmetric += int(a == c)
                elif all(
                    sum(r * s for r, s in zip(m, row)) == 0 for row in constraints
                ):
                    assert (w, x) not in permitted
                    permitted.add((w, x))
                tally["ordered assignments"] += 1
            assert symmetric + len(permitted) <= 2 * h * h
            total += symmetric
        assert total == h * h * k * k


if __name__ == "__main__":
    test_threshold()
    test_residual()
    test_assignments()
    print(dict(tally))

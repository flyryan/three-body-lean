"""Direct absolute-coordinate determinant tests at the projected base points.

Matched arithmetic is independent of the abstract X,Y,MY moment calculation.
All computations are over the prime field of characteristic 67.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "pencil-probes"))
import importlib.util

src = Path(__file__).resolve().parents[1] / "pencil-probes" / "site.py"
spec = importlib.util.spec_from_file_location("site_data", src)
site = importlib.util.module_from_spec(spec)
spec.loader.exec_module(site)
site.ring(67)
P0 = site.prime0
t, p, w, a, h, e = site.C.gens()
C = site.C
X = (0, 2, 3, 6)
one, zero = site.one, site.zero


def direct(swap):
    data = dict(
        v=X,
        T=one if swap else t,
        P=p,
        Z=w,
        M=a,
        R=one,
        D=t if swap else one,
        masses=site.weights(X, h, one),
    )
    raw = {
        n: F / a ** (1 if n % 2 else 2)
        for n, F in site.jets.expand(8, B=zero, **data).items()
        if n >= 5
    }
    j = raw[5].subs({1: 0})
    u = 2 * raw[5].derivative(1)
    g = raw[6] - (raw[6].derivative(1) / raw[5].derivative(1)) * raw[5]
    assert raw[5] == j + p * u / 2

    def contracted(f, n):
        # Change direction to u*T - 2*j*X. Divide determinant by u^3.
        d = (n - 5) // 2
        q = zero
        for (i, l, k, b, c, _), y in f.to_dict().items():
            assert b % 2 == 0 and 2 * d + 1 >= l + 2 * k + b
            q += (
                int(y)
                * t**i
                * h**c
                * (-2 * j) ** l
                * u ** (2 * d + 1 - l - 2 * k - b)
                * w**k
                * a ** (b // 2)
            )
        return q / u

    return u, j, g, {n: contracted(f, n) for n, f in raw.items() if n >= 7}


def solve(A):
    c, d = A[7], A[8]
    assert not c.derivative(2)
    s = c.derivative(3)
    v = d.derivative(3)
    u = d.derivative(2)
    b = c - s * a
    f = d - v * a - u * w
    delta = b * v - f * s

    def reduce(n):
        g = A[n]

        def term(i, j):
            return C.from_dict(
                {
                    (x[0], 0, 0, 0, x[4], 0): z
                    for x, z in g.to_dict().items()
                    if x[3] == i and x[2] == j
                }
            )

        lead = term(2, 0) * b * b - term(1, 0) * b * s + term(0, 0) * s * s
        mix = term(0, 1) * s - term(1, 1) * b
        short = u * lead + mix * delta
        if n == 9:
            assert not term(0, 2)
            return short
        return u * short + term(0, 2) * delta**2

    return reduce(9), reduce(10)


def at(b, x, y):
    return int(b(x, 0, 0, 0, y, 0))


def read(f, x, y):
    return sum(
        (int(c) * x ** exp[0] * y ** exp[4] for exp, c in f.to_dict().items()), zero
    )


def local(g, x, y):
    inv = pow(at(g.derivative(4), x, y), -1, 67)
    r = one * y
    for n in range(1, 10):
        r -= inv * int(read(g, x + t, r).to_dict().get((n, 0, 0, 0, 0, 0), 0)) * t**n
    assert not read(g, x + t, r) % t**10
    return r


branches = {
    False: [(0, -8, -24), (2, 3, -26), (4, -8, -13), (-7, 23, 17)],
    True: [(0, 7, 18)],
}


def inspect():
    for swap in [False, True]:
        u, j, g, B = direct(swap)
        x, y = solve(B)
        assert [v.degrees()[0::4] for v in (x, y)] == [(24, 13), (27, 16)]
        r, s = [g.resultant(q, 4) for q in (x, y)]
        assert r.gcd(s) == (
            (t + 7) ** 6 * t**8 * (t - 4) ** 8 * (t - 2) ** 8
            if not swap
            else t**8 * (t - 34) ** 8 * (t - 17) ** 8 * (t - 19) ** 6
        )
        print(
            "swap",
            swap,
            "degrees",
            r.degrees()[0],
            s.degrees()[0],
            "gcd",
            r.gcd(s).factor(),
        )
        for i, l, k in branches[swap]:
            gy = g.subs({0: i})
            assert gy == gy.derivative(4).derivative(4) * (h - l) * (h - k) / 2
            assert at(u, i, l) == at(j, i, l) == at(x, i, l) == at(y, i, l) == 0 and at(
                x, i, k
            )
            r = local(g, i, l)
            first = lambda f, z: int(
                read(f, t + i, r).to_dict().get((z, 0, 0, 0, 0, 0), 0)
            )
            e = 6 if i == -7 else 8
            assert first(u, 1) and all(not first(x, n) for n in range(e))
            assert first(x, e)
            print(
                i,
                l,
                "wrong",
                at(x, i, k),
                "P1",
                first(u, 1),
                "pitch",
                -2 * first(j, 1) * pow(first(u, 1), -1, 67) % 67,
                "short",
                first(x, e) * pow(first(u, 1), -e, 67) % 67,
            )


if __name__ == "__main__":
    inspect()

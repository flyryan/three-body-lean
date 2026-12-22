"""Switch to the actual pair basis d=d01=0 on both transverse columns."""

from positive import *
from functools import cache


def physical():
    m, Z0, skew = frame()
    T = [v - e * y for v, y in zip(Y, X)]
    W = [v - y for v, y in zip(E, X)]
    s = Z0[1]

    @cache
    def op(i, j):
        (a, b, c) = moment(m, T, W, i, j)
        return ((a + e * b + c) * s**j, b * s**j, c * s ** (j - 1))

    d = {"l": one}
    for i, j in [(1, 0), (0, 1), (2, 0), (3, 0), (4, 0), (5, 0), (1, 1), (2, 1)]:
        v = op(i, j)
        for z, tag in zip(v, jet.force(i, j)):
            if not tag:
                assert not z
            elif tag == 1:
                assert not (z + 1)
            else:
                d[str(tag).lstrip("-")] = z if str(tag).startswith("-") else -z
    return d


if __name__ == "__main__":
    d = physical()
    m, Z0, h = frame()
    prior = vector(m, Z0)
    for n, test in enumerate(jet.eliminated()[:3]):
        P = unpack(d, test)
        Q = unpack(prior, test)
        assert len(P) == len(Q)
        assert all(
            not (u - v - (e if n == i == 0 else 0))
            for i, (u, v) in enumerate(zip(P, Q))
        )
        print("diff", n, [str(a - b)[:80] for a, b in zip(P, Q)])
    for k, v in d.items():
        print(k, v.dims())

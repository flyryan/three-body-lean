"""Exact sign trials using positive charts, no numerical tolerance."""

from positive import *

M = 2 + 5 * r0 + 4 * r0**2 - r0**3 - 2 * r0**4 - r0**5


def chart(p, low, high, odd):
    i, j = map(int, p.degrees())
    assert j % 2 == 0
    j //= 2
    # Substitute ((low+high*r)/(1+r), e^2 = w/((1+w)*(2+r)^2) or (1+w)/(w r^2)).
    a = low * unit + high * r0
    b = 1 + r0
    c = (e0 if odd else (1 + e0)) * b**2
    d = (1 + e0 if odd else e0) * ((a + 2 * b if odd else a) ** 2)
    first = [a**i0 * b ** (i - i0) for i0 in range(i + 1)]
    second = [c**j0 * d ** (j - j0) for j0 in range(j + 1)]
    out = [o] * (j + 1)
    for (l, t), coeff in p.to_dict().items():
        assert t % 2 == 0
        out[int(t) // 2] += first[int(l)] * coeff
    return sum(x * y for x, y in zip(out, second))


def num(p):
    c = list(p.to_dict().values())
    m = sum(1 for x in c if x > 0)
    return m, len(c) - m


def check(P, a, b, odd, name, strict=False):
    v = chart(P.n, a, b, odd)
    w = chart(P.d, a, b, odd)
    pn, nn = num(v)
    pd, nd = num(w)
    if pn == pd == 0 or nn == nd == 0:
        assert v(1, 1) * w(1, 1) > 0
        if strict:
            assert v(0, 1) * w(0, 1) > 0
        print(name, pn + nn, pd + nd, "ok")
        return True
    assert odd and a > 0
    # A zero of the mass margin meets the endpoint w=infinity in these coordinates.
    # Work coefficient by coefficient in w and remove only positive margin powers.
    for poly in (P.n, P.d):
        j = int(poly.degrees()[1])
        F = sum(
            c
            * r0 ** int(l)
            * (r0 + 2) ** (j - int(t))
            * e0 ** int(t // 2)
            * (1 + e0) ** int((j - t) // 2)
            for (l, t), c in poly.to_dict().items()
        )
        factors = []
        for k in range(j // 2 + 1):
            W = sum(c * r0 ** int(l) for (l, u), c in F.to_dict().items() if u == k)
            mult = 0
            while W and W % M == 0:
                W = W / M
                mult += 1
            p, n = num(chart(W, a, b, True))
            assert p and not n
            assert W(a, 0) > 0
            factors.append(mult)
        print(name, poly.degrees(), "positive, margin exponents", *factors)
    return True


def inspect():
    m, Z, w = frame()
    z = vector(m, Z)
    PH, G0, G1, G2 = jet.eliminated()
    c, b, a = unpack(z, G0)
    d, j, l, k = unpack(z, G1)
    t = fmpq(3, 7)
    for x, y, odd in [(0, fmpq(3, 2), False), (t, fmpq(3, 2), True)]:
        print("ordinary range", x, y, odd)
        for u, s in [(-c, "C"), (4 * a * c - b * b, "discriminant")]:
            check(u, x, y, odd, s, odd)
    print("small range")
    tests = dict(
        const=-c,
        linear=-c + b / (6 * r),
        endpoint=-c + b / (6 * r) - a / (36 * r**2),
        slope=-b,
        quad=-l,
        one=-j,
        zero=-d,
        lead=k + 6 * r * l + 36 * r**2 * j + 216 * r**3 * d,
    )
    for name, u in tests.items():
        check(u, 0, t, True, name)


if __name__ == "__main__":
    inspect()

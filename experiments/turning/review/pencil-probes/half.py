def linear(f, X):
    d = X.degrees().index(1)
    a = f.subs({d: 0})
    b = f.derivative(d)
    assert a + X * b == f
    return -a, b


def sub(f, X, a, b=1, D=None):
    d = X.degrees().index(1)
    if D == None:
        D = f.degrees()[d]
    assert f.degrees()[d] <= D
    r = [one]
    s = [one]
    for i in range(D):
        r.append(r[-1] * a)
        s.append(s[-1] * b)
    v = zero
    chunks = {}
    for mon, c in f.to_dict().items():
        dm = list(mon)
        j = dm[d]
        dm[d] = 0
        chunks.setdefault(j, {})[tuple(dm)] = c
    return sum((C.from_dict(y) * r[j] * s[D - j] for j, y in chunks.items()), zero)


def eliminc(X=(0, 2, 3, 6), N=10, verbose=True):
    P, J, g, k, lev, inc = rows(X, N)
    H, L = linear(P, h)
    assert H.gcd(L).is_constant()
    s = sub(J, h, H, L, 1)
    if verbose:
        print("J:", s.factor(), "L", L)
    inc = {
        n: sub(f.compose(t, p, z, m * L, h, e), h, H, L, n - 3) / L ** (n - 4)
        for n, f in inc.items()
    }
    assert not inc[4] and not inc[5]
    a, b = linear(inc[6], p)
    if verbose:
        print("ap", a.degrees(), "bp", b.factor(), "C", a.gcd(b).factor())
    a0, b0 = a, b
    d = a.gcd(b)
    a, b = a / d, b / d
    f = sub(inc[7], p, a, b)
    c, d = linear(f, z)
    if verbose:
        print("az", c.degrees(), "bz", d.factor(), "C", c.gcd(d).factor())
    u = c.gcd(d)
    c, d = c / u, d / u
    result = {}
    for j in range(8, N + 1):
        f = sub(sub(inc[j], p, a, b), z, c, d)
        g = zero
        for _ in range(j - 4 + 1):
            u = f.subs({3: 0})
            g = g.gcd(u)
            f = (f - u) / m
        assert not f
        f = sub(sub(inc[j], p, a, b), z, c, d) / g
        if verbose:
            print(j, brief(f), g.factor())
        result[j] = f
    return result


def half(X=(0, 2, 3, 6), N=10):
    q = eliminc(X, N)
    gcd = zero
    for i in range(8, N):
        for j in range(i + 1, N + 1):
            r = q[i].resultant(q[j], 3)
            gcd = gcd.gcd(r)
            print(
                "res",
                i,
                j,
                r.degrees()[0],
                gcd.degrees()[0],
                (gcd.factor() if gcd.degrees()[0] < 80 else ""),
            )
    print("common degree", gcd.degrees()[0])
    if gcd.degrees()[0] >= 80:
        print(gcd.factor())

import flat as F


def show(p, n):
    F.witness(p, n)
    t, h, a, w, one, zero = F.t, F.h, F.a, F.w, F.one, F.zero

    def read(f, x, y):
        return sum(
            (int(c) * x ** exp[0] * y ** exp[4] for exp, c in f.to_dict().items()), zero
        )

    def at(f, x, y):
        return int(f(x, 0, 0, 0, y, 0))

    P, J, g, q = F.direct(False)
    y = (n + 2) * pow(2, -1, p) % p
    x = 1 + t
    inv = pow(at(g.derivative(4), 1, y), -1, p)
    r = one * y

    def val(f):
        if not f:
            return (-1, None)
        k = min(ex[0] for ex in f.to_dict())
        return (k, int(f.to_dict()[(k, 0, 0, 0, 0, 0)]))

    def pair(f):
        return val(read(f, x, r) % t**16)

    for i in range(1, 16):
        r -= inv * int(read(g, x, r).to_dict().get((i, 0, 0, 0, 0, 0), 0)) * t**i
    assert not read(g, x, r) % t**16
    print("p,j", pair(P), pair(J))
    for order, u in q.items():
        items = {}
        for (k, ip, z, b, l, _), v in u.to_dict().items():
            items[b, z] = items.get((b, z), zero) + int(v) * t**k * h**l
        print(order, {b: pair(f) for b, f in items.items()})
    print("S,L", list(map(pair, F.solve(q))))


if __name__ == "__main__":
    show(31, 4)
    show(67, 4)

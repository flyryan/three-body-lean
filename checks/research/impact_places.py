"""Rebuild the two residue-field certificates for the 41:59 split.

Run python3 -B checks/research/impact_places.py next to the other impact scripts.
Use --emit 19 or --emit 107 for the corresponding Lean data block on stdout.
Standard library only. This file uses the original reduced equations P4..P8
and interpolation. Lean independently checks the polynomial identities,
every residue, the projective boundary and the physical implication.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import factorial

from impact_twenty import check, read_rows, sources


def trim(a):
    i = len(a)
    while i and not a[i-1]:
        i -= 1
    return a[:i]


def at(a, x):
    value = 0
    for c in reversed(a):
        value = value*x + c
    return value


def add(a, b, k=1):
    c = a + [0]*max(0, len(b)-len(a))
    for i, v in enumerate(b):
        c[i] += k*v
    return trim(c)


def product(a, b):
    c = [0]*(len(a)+len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)


def fit(v):
    # Convert the equally spaced Newton interpolation form to powers.
    values = v[:]
    a, base = [], [1]
    for i in range(len(v)):
        c, r = divmod(values[0], factorial(i))
        check(r == 0, "nonintegral forward difference")
        a = add(a, base, c)
        values = [y-x for x, y in zip(values, values[1:])]
        base = product(base, [-i, 1])
    check(all(at(a, j) == x for j, x in enumerate(v)), "interpolation")
    return a


def values(k, r, t, moving):
    det = 2268-450*t-50000*t**2+52500*k*t**3
    wide = 63-63*r-(4215+375*r)*t+(525*k*r+7575*k-7500)*t**2+4500*k*t**3
    thin = 2575+125*r-(525*k*r+7575*k+7500)*t+18000*k*t**2
    first = 278784*(4*k-3)**3*t**4*wide*det - 25*thin**2*r**2
    row = read_rows(Fraction(wide, det), Fraction(thin, det), t, k*t)
    if moving:
        second = (row(4)*row(7)-row(5)*row(6))*det**2
    else:
        second = row(8)*det**3
    check(second.denominator == 1, "uncleared denominator")
    return first, int(second)


def tables(k, moving):
    data = [[values(k, r, t, moving) for r in range(5)] for t in range(13)]
    for i in range(2):
        rows = [fit([a[i] for a in line]) for line in data]
        cols = [fit([row[j] if j < len(row) else 0 for row in rows]) for j in range(5)]
        size = max(map(len, cols))
        table = [trim([col[j] if j < len(col) else 0 for col in cols]) for j in range(size)]
        for t, r in [(-1, -2), (31, 13), (127, -49)]:
            check(at([at(row, r) for row in table], t) == values(k, r, t, moving)[i],
                  "polynomial off grid")
        yield table


def reduce_mod(a, p):
    return trim([x % p for x in a])


def bezout(p, a, b, moving):
    u, v, s, w = [1], [], [], [1]
    x, y = reduce_mod(a, p), reduce_mod(b, p)
    while y:
        while len(x) >= len(y):
            f = [0]*(len(x)-len(y)) + [x[-1]*pow(y[-1], -1, p) % p]
            x = reduce_mod(add(x, product(f, y), -1), p)
            u = reduce_mod(add(u, product(f, s), -1), p)
            v = reduce_mod(add(v, product(f, w), -1), p)
        x, y = y, x
        u, v, s, w = s, w, u, v
    check(len(x) == 1 or (not moving and len(x) == 2 and x[0] == 0), "unresolved factor")
    f = [0]*(1 + int(not moving) - len(x)) + [pow(x[-1], -1, p)]
    u, v = reduce_mod(product(u, f), p), reduce_mod(product(v, f), p)
    answer = [1] if moving else [0, 1]
    check(reduce_mod(add(product(a, u), product(b, v)), p) == answer, "Bezout equation")
    check(reduce_mod(add(product(a, u), product(b, v+[1])), p) != answer, "control")
    return u, v


def block(p):
    moving = p == 19
    k = (2743*pow(324, -1, p)) % p
    A, B = tables(k, moving)
    ws = []
    for j in range(p):
        a, b = ([at(row, j) for row in table] for table in (A, B))
        u, v = bezout(p, a, b, moving)
        ws.append(f"({u}, {v})")

    def show(name, kind, items):
        return "def " + name + " : " + kind + " :=\n  [" + ",\n   ".join(map(str, items)) + "]"

    return "\n\n".join([show("first", "Strip.Rows", A), show("second", "Strip.Rows", B),
                           show("witnesses", "List Strip.Witness", ws)])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=int, choices=[19, 107])
    args = parser.parse_args()
    if args.emit:
        print(block(args.emit))
        return
    for p, name in [(19, "Nineteen"), (107, "Twenty")]:
        text = (sources() / f"SpaceRarity{name}.lean").read_text(encoding="utf-8")
        data = text.split("-- begin tables\n", 1)[1].split("\n-- end tables", 1)[0]
        check(data == block(p), f"data mismatch for {p}")
        print(f"mod {p}: both tables and all {p} witnesses reproduced, {p} alterations rejected")


if __name__ == "__main__":
    main()

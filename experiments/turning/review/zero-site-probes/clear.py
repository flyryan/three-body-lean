"""Clear common denominators within each volume identity. No trusted output."""

from forms import projected
from math import lcm, gcd
import json


def primes():
    n = 13
    while True:
        if all(n % d for d in range(2, n)):
            yield n
        n += 1


def extract():
    labels = {}
    occurrences = {
        (i, j)
        for i in range(8)
        for j in range(4)
        if 1 < i + 2 * j <= 7 and (i, j) != (1, 0)
    }
    names = ["l"]
    for i, j in sorted(occurrences, key=lambda x: (sum(x), 2 ** x[0] * 3 ** x[1])):
        for c in "XYZ":
            if c + str(i) + str(j) != "Z20":
                names.append(f"{c}{i}{j}")
    labels = dict(zip(names, primes()))
    data, order, seen = projected()
    tables = {}
    for n, row in data.items():
        if n < 6:
            continue
        z = row.to_dict()
        d = lcm(*(int(c.q) for c in z.values()))
        c0 = gcd(*(int(c * d) for c in z.values()))
        assert d % c0 == 0
        d //= c0
        terms = {}
        for exp, c in z.items():
            a, r, w = exp[2:5]
            assert a % 2 == n % 2 and min(r, a) >= 1 and a + 2 * r + 2 * w + 2 == n
            inds = [
                labels[s]
                for s, q in zip(order, exp)
                if s not in ("r", "w", "a")
                for _ in range(q)
            ]
            assert sum(i >= 61 for i in inds) < r
            assert int(c * d) == c * d
            terms.setdefault((w, r - 1), []).append((int(c * d), sorted(inds)))
        tables[n] = dict(
            den=d, terms=[[k, w, sorted(terms[w, k])] for w, k in sorted(terms)]
        )
    return labels, tables


if __name__ == "__main__":
    print(json.dumps(extract(), default=int))

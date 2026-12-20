#!/usr/bin/env python3
"""Compare SurveyRun against direct velocity calculations on integer points.

Run from the directory containing SurveyRun.lean with the Lean search
path set as in the guide. Python 3.10+, standard library only.
This is an extra implementation check. The proof uses no generated data.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from pathlib import Path
from random import Random
import subprocess
import sys

indices = range(4)
pairs = list(combinations(indices, 2))
orders = list(permutations(indices))


def square(x, y):
    return sum((a - b) ** 2 for a, b in zip(x, y))


def collinear(u):
    v = next((p for p in u if p != u[0]), u[0])
    x, y = v[0] - u[0][0], v[1] - u[0][1]
    return all(x * (b - u[0][1]) == y * (a - u[0][0]) for a, b in u)


def decompose(n):
    # n positive, small integer. Return n = b^2 * d, d squarefree.
    b, p = 1, 2
    while p * p <= n:
        while n % (p * p) == 0:
            n //= p * p
            b *= p
        p += 1
    return b, n


def central(m, u):
    # In each square class calculate the full force as a vector and
    # compare to position relative to the mass center. Coefficients of
    # square roots of distinct squarefree integers are independent over Q.
    total = sum(m)
    offsets = [total * y - sum(m[j]*u[j][k] for j in indices)
               for point in u for k, y in enumerate(point)]
    pivot = next(i for i, r in enumerate(offsets) if r)
    classes = {}
    for i, j in pairs:
        n = square(u[i], u[j])
        b, d = decompose(n)
        f = classes.setdefault(d, [Q(0)] * 8)
        for k in range(2):
            h = Q((u[j][k] - u[i][k]) * b, n*n)
            f[2*i+k] += m[j] * h
            f[2*j+k] -= m[i] * h
    return all(r * f[pivot] == offsets[pivot] * a for f in classes.values()
               for r, a in zip(offsets, f))


def direct(m, u):
    if min(m) <= 0:
        return "badMass"
    if len(set(u)) < 4 and collinear(u):
        return "repeatedLine"
    for p in orders:
        if all(m[i] == m[p[i]] for i in indices) and any(u[i] != u[p[i]] for i in indices):
            if all(square(u[i], u[j]) == square(u[p[i]], u[p[j]]) for i, j in pairs):
                return "yes"
    if len(set(u)) == 4 and central(m, u):
        return "centralGap"
    return "no"


def inputs():
    a = [(0,0), (1,0), (2,0), (3,0)]
    b = [(0,0), (0,0), (1,2), (2,1)]
    cases = [
        ([63, 148, 107, 126], a),
        ([63, 148, 107, Q(126) + Q(1, 10**120)], a),
        ([63, 148, 107, Q(126) - Q(1, 10**120)], a),
        ([63, 85, 85, 63], a),
        ([31, 31, 3, 2], [(1,4), (-1,-4), (-4,1), (8,-2)]),
        ([2, 2, 5, 5], [(1,0), (3,0), (2,5), (2,-5)]),
        ([2, 2, 3, 3], [(1,2), (-1,-2), (4,7), (-4,-7)]),
        ([1, 1, 1, 1], [(0,0), (1,0), (1,1), (0,1)]),
        ([1, 2, 3, 3], b),
        ([1, 1, 3, 4], b),
        ([1, 2, 3, 3], [(0,0), (0,0), (1,2), (1,-3)]),
        ([1, 2, 3, 4], [(0,0), (0,0), (1,2), (2,4)]),
        ([1, 1, 2, 2], [(0,0), (0,0), (1,2), (1,2)]),
        ([1, 1, 2, 2], [(4,-2)]*4),
        ([1, 0, 3, 3], b),
    ]
    for m, u in cases:
        for k, p in enumerate(orders):
            # Scale masses and square lengths independently.
            scale = (Q(1), Q(13,19), Q(79,11))[k%3]
            length = (Q(1), Q(3,7), Q(142,3), Q(127,59))[k%4]
            values = [m[i]*scale for i in p]
            vectors = [u[i] for i in p]
            data = [square(vectors[i], vectors[j])*length for i, j in pairs]
            yield values + data, direct(values, vectors)
    rng = Random(204851)
    for _ in range(144):
        u = [(rng.randrange(-10, 11), rng.randrange(-10, 11)) for _ in indices]
        m = [Q(rng.randrange(1, 8), rng.randrange(1, 21)) for _ in indices]
        yield m + [square(u[i], u[j]) for i, j in pairs], direct(m, u)
    for a0 in [1, 2, 7, 997]:
        for d in [2, 7, 89]:
            m = [63*a0, 63*d+22*a0, 63*a0+22*d, 63*d]
            yield m + [square(a[i], a[j]) for i, j in pairs], direct(m,a)
    for n in [Q(1), Q(7,13), Q(1,10**120)]:
        yield [1, 2, 3, 4] + [n]*6, "noFlatDiagram"
        yield [1, 2, 3, 4] + [-n, n, n, n, n, n], "noFlatDiagram"
        yield [1, 2, 3, 4] + [9*n, n, n, n, n, 0], "noFlatDiagram"
    yield ["-0.5", 1, 2, 3, 0, 5, 5, 5, 5, 4], "badMass"
    yield ["1.00", 1, "2.25", "9/4", 0, 5, 5, 5, 5, "4.00"], "yes"


def main():
    rows = list(inputs())
    source = Path(sys.argv[1] if len(sys.argv) > 1 else "SurveyRun.lean")
    batch = "".join(" ".join(map(str, fields)) + "\n" for fields, _ in rows)
    p = subprocess.run(["lean", "--run", str(source), "--stdin"],
                       text=True, input=batch, capture_output=True)
    if p.returncode:
        raise SystemExit(p.stdout[-1000:]+p.stderr[-1000:])
    answers = p.stdout.splitlines()
    if len(answers) != len(rows):
        raise RuntimeError(len(rows), len(answers), answers[:2])
    counts = Counter()
    for i, ((fields, tag), answer) in enumerate(zip(rows, answers)):
        if answer.split()[0] != tag:
            raise ValueError(i+1, fields, tag, answer)
        counts[tag] += 1
    print(f"PASS {len(rows)} rows", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()

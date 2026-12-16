"""Independent exact differentiation of the Newtonian equations at launch.

Run with Python 3.12 and SymPy 1.14. Coordinates below are the examples in
SpatialSideExample.lean, SpatialSideExamples.lean and SpatialCongruencePlanar.lean.
All coefficients are Taylor coefficients (ordinary derivative divided by n!).
This script does not use the scalar equations or the comparison program in Lean.
"""

from math import factorial

import sympy as sy

G, A, B, C = sy.symbols("G m_A m_B m_C", positive=True)
MASSES = (A, B, C)
PAIRS = ((0, 1), (1, 2), (2, 0))
HALF = sy.Rational(1, 2)


def power(series, exponent):
    """Expand the power of a series f using f g' = exponent g f'."""
    terms = [series[0] ** exponent]
    for n in range(1, len(series)):
        top = sum(((exponent + 1) * k - n) * series[k] * terms[n - k]
                  for k in range(1, n + 1))
        terms.append(sy.expand(top / (n * series[0])))
    return terms


def squared(edge):
    return [sy.expand(sum(edge[k].dot(edge[n-k]) for k in range(n+1)))
            for n in range(len(edge))]


def record(P, V, order):
    q = [[sy.Matrix(x), sy.Matrix(v)] for x, v in zip(P, V, strict=True)]
    for n in range(order - 1):
        accelerations = [sy.zeros(3, 1) for _ in q]
        for i, j in PAIRS:
            edge = [q[j][k] - q[i][k] for k in range(n+1)]
            weights = power(squared(edge), -3 * HALF)
            pull = sum((edge[k] * weights[n-k] for k in range(n+1)),
                       start=sy.zeros(3, 1))
            accelerations[i] += G * MASSES[j] * pull
            accelerations[j] -= G * MASSES[i] * pull
        for path, accel in zip(q, accelerations, strict=True):
            path.append((accel / ((n+1)*(n+2))).expand())
    return [power(squared([b-a for a, b in zip(q[i], q[j], strict=True)]), HALF)
            for i, j in PAIRS]


def difference(P, V, W, order):
    left, right = record(P, V, order), record(P, W, order)
    for n in range(order + 1):
        delta = tuple(sy.factor(factorial(n) * (a[n] - b[n]))
                      for a, b in zip(left, right, strict=True))
        if n < order and any(x != 0 for x in delta):
            raise ArithmeticError(f"Unexpected order {n} difference {delta}")
    if not any(x.is_positive is True or x.is_negative is True for x in delta):
        raise ArithmeticError(f"Missing order {order} difference {delta}")
    print(f"First difference at order {order} in AB, BC, CA = {delta}")
    return delta


if __name__ == "__main__":
    regular = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    right = ((0, 0, 0), (1, 0, 0), (0, 2, 0))
    difference(right, ((0, 0, 0), (0, 1, 0), (-2, 0, 0)),
               ((0, 0, 0), (0, -1, 0), (2, 0, 0)), 3)
    difference(regular, ((1, 2, 0), (0, 0, 3), (1, -1, 0)),
               ((-1, -2, 0), (2, 0, 1), (-1, 1, 0)), 4)
    fifth = difference(regular, ((1, 2, 0), (-1, 0, 1), (1, -1, 0)),
                       ((1, 0, 2), (1, 0, -1), (-1, 1, 0)), 5)
    if fifth != (27*G*C/2, 0, -27*G*B/2):
        raise ArithmeticError(f"Unexpected fifth derivative {fifth}")

"""Independent arithmetic tests of the negative-energy collapse-time bound.

Compute the first-order Taylor coefficients directly from positions,
velocities and Newtonian pair accelerations. No lifted phase variables
or time derivatives from the comparison proof are used.
"""

from math import isqrt
from random import Random

from equations import add, dot, require, scale, sub
from flint import arb as R
from flint import arb_series as Series
from flint import ctx
from flint import fmpq as F

IDX = range(3)
LINE = ((-1, 0, 0), (0, 0, 0), (1, 0, 0))
TRIANGLE = ((0, 0, 0), (1, 2, 2), (F(8, 3), F(-8, 3), F(4, 3)))
ONE = (1, 1, 1)
ZERO = ((0, 0, 0),) * 3


def root(q):
    n, d = isqrt(int(q.p)), isqrt(int(q.q))
    require(d > 0 and F(n, d) ** 2 == q, "non-rational distance")
    return F(n, d)


def centered(m, X):
    y = scale(F(1, sum(m)), add(*(scale(m[i], X[i]) for i in IDX)))
    return tuple(sub(x, y) for x in X)


def state(m, G, X, V):
    X, V = centered(m, X), centered(m, V)

    def length(i, j):
        d = sub(X[i], X[j])
        return root(dot(d, d))

    def product(A, B):
        return sum(m[i] * dot(A[i], B[i]) for i in IDX)

    acc = tuple(
        add(
            *(
                scale(G * m[j] / length(i, j) ** 3, sub(X[j], X[i]))
                for j in IDX
                if j != i
            )
        )
        for i in IDX
    )
    I, r, K = product(X, X), product(X, V), product(V, V)
    B = sum(G * m[i] * m[j] / length(i, j) for i in IDX for j in range(i))
    energy = K / 2 - B
    require(energy < 0 and I > 0, "outside theorem")
    aligned = V == tuple(scale(r / I, x) for x in X) and acc == tuple(
        scale(-B / I, x) for x in X
    )
    return I, r, K, energy, product(X, acc), aligned


def compare(data):
    I, r, K, e, force, aligned = data
    ell = R(-2 * e).sqrt()
    x = Series([R(I), R(2 * r)]).sqrt()
    p = Series([R(r), R(K + force)])
    y = p / x / ell
    a = y.atan() + R.pi() / 2
    result = x / ell * ((1 + y * y) * a + y)
    require(result.prec >= 2 and result[0] > 0, "nonpositive time")
    slope = 1 + result[1]
    other = (1 + y[0] * a[0]) * R(K - r * r / I) / ell**2
    require(
        (slope - other).contains(0) and abs(slope - other) < R("1e-100"),
        "clock identity",
    )
    if K * I > r * r:
        require(slope > 0 and not aligned, "transverse gain")
    else:
        require(K * I == r * r and slope.contains(0), "radial rate")
    return result[0]


def radial():
    # Outer unit masses starting at +1 and -1 with gravity 4/5 obey
    # a'' = -1/a^2. Solve the radius equation a = A*(1-cos(theta))
    # at a=1 for each branch, independently of the arctangent clock.
    n = 0
    for k in range(-140, 141):
        b = F(k, 100)
        case = state(ONE, F(4, 5), LINE, tuple(scale(b, x) for x in LINE))
        require(case[-1], "central ray misclassified")
        predicted = compare(case)
        peak = F(1) / (2 - b * b)
        theta = R(1 - 1 / peak).acos()
        if b > 0:
            theta = 2 * R.pi() - theta
        actual = R(peak) * R(peak).sqrt() * (theta - theta.sin())
        require(
            (actual - predicted).contains(0) and abs(actual - predicted) < R("1e-100"),
            "arc",
        )
        require(abs(actual + R("1e-70") - predicted) > R("1e-71"), "shift undetected")
        n += 1
    rest = compare(state(ONE, F(4, 5), LINE, ZERO))
    require(R("1.11072") < rest < R("1.11073"), "rest time")
    print("PASS", n, "Kepler arcs and shifted controls. Rest time", rest.str(13))


def twins():
    # Equal mass, gravity, energy, size, radial rate, center and spin.
    g = F(429, 311)
    first = state(ONE, g, LINE, ZERO)
    second = state(
        ONE,
        g,
        tuple((F(i, 7), 0, 0) for i in (3, -8, 5)),
        tuple((F(i, 7), 0, 0) for i in (-13, 2, 11)),
    )

    def inputs(q):
        return q[0], q[1], q[3]

    require(inputs(first) == inputs(second) == (2, 0, F(-2145, 622)), "matching data")
    require(first[-1] and not second[-1] and second[2] == 6, "boundary classification")
    require((compare(first) - compare(second)).contains(0), "different bounds")
    print(
        "PASS same inputs to the time formula, different endpoint tests",
        compare(first).str(13),
    )


def trials():
    rng = Random(4312026)
    n = 0
    for i in range(512):
        m = tuple(rng.randint(1, 9) for _ in IDX)
        V = tuple(tuple(F(rng.randint(-10, 10), 40) for _ in IDX) for _ in IDX)
        Q = TRIANGLE if i % 2 else LINE
        h = state(m, F(2), Q, V)
        require(h[2] * h[0] > h[1] ** 2, "expected a transverse component")
        compare(h)
        n += 1
    for k in [1, 10, 20, 40]:
        h = state(ONE, F(4, 5), LINE, ((0, 0, 0), (0, F(1, 10**k), 0), (0, 0, 0)))
        compare(h)
    print("PASS", n, "nonradial starts and 4 small transverse perturbations")


if __name__ == "__main__":
    ctx.prec = 512
    ctx.cap = 2
    radial()
    twins()
    trials()

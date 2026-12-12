"""A second test of zero angular momentum scattering, using physical
Jacobi columns, Arb polynomials and a three-component comparison.
Does not call the sphere integrator or read its outputs.
"""

from __future__ import annotations

from fractions import Fraction as F

from flint import arb as R
from flint import arb_mat as Matrix
from flint import arb_poly as Poly
from flint import arb_series as S
from flint import ctx


def initialize(bits=420):
    global k, root2, B, amp, center, width
    ctx.prec = bits
    ctx.cap = 180
    k = (1 + R(13).sqrt()) / 4
    root2 = R(2).sqrt()
    B = (
        (root2, 0),
        (1 / root2, R(3).sqrt() / root2),
        (-1 / root2, R(3).sqrt() / root2),
    )
    center = R(75214266688974325681907887150181815223743184681) / 2**160
    width = R("5e-25")
    amp = 1 / R(32768)


def gaps(y):
    a, b, c, d = y[:4]
    return [(a * p + c * q, b * p + d * q) for p, q in B]


def sq(x, y):
    return x * x + y * y


def force(X):
    o = X[0][0] * 0
    f = [o] * 4
    for (x, y), (p, q) in zip(X, B, strict=True):
        f[0] = f[0] - x * p
        f[1] = f[1] - y * p
        f[2] = f[2] - x * q
        f[3] = f[3] - y * q
    return [v * (R(1) / 6) for v in f]


def physical(y, t, d=None):
    V = y[8]
    U = t[8]
    X = gaps(y)
    H = gaps(t)
    if d is None:
        d = [sq(x, z).rsqrt() for x, z in X]
    forces = []
    variations = []
    partial = []
    for (x, z), (a, b), q in zip(X, H, d, strict=True):
        m = q * q
        m3 = m * q
        L = (x * a + z * b) * m3
        A = m * L * 3
        forces.append((x * m3, z * m3))
        variations.append((a * m3 - x * A, b * m3 - z * A))
        partial.append(L)
    f = force(forces)
    df = force(variations)
    return (
        [y[j + 4] - y[j] * V for j in range(4)]
        + [f[j] + y[j + 4] * V * R(".5") for j in range(4)]
        + [sum(d) * (R(1) / 6) - V * V * R(".5")],
        [t[j + 4] - t[j] * V - y[j] * U for j in range(4)]
        + [df[j] + (t[j + 4] * V + y[j + 4] * U) * R(".5") for j in range(4)]
        + [-sum(partial) * (R(1) / 6) - U * V],
    )


def rest():
    y = [1 / root2, R(0), R(0), 1 / root2]
    Y = y + [-x for x in y] + [R(-1)]

    def jac(i):
        return physical(Y, [R(int(i == j)) for j in range(9)])[1]

    return Y, Matrix([jac(j) for j in range(9)]).transpose()


def start_series(order):
    base, J = rest()

    def first(c, d):
        z = [h * amp / (2 * root2) for h in (c, d, d, -c)]
        return z + [h * (k - 1) for h in z] + [R(0)]

    z = [S([x, p], prec=order + 1) for x, p in zip(base, first(1, center), strict=True)]
    w = [S([0, p], prec=order + 1) for p in first(0, width)]
    for j in range(2, order + 1):
        m = Matrix(
            [[k * j * int(a == b) - J[a, b] for b in range(9)] for a in range(9)]
        )
        L, T = physical(z, w)
        b = Matrix([[x[j], y[j]] for x, y in zip(L, T, strict=True)])
        ans = m.solve(b)
        for i in range(9):
            z[i][j] = ans[i, 0]
            w[i][j] = ans[i, 1]
    return z, w


def step_series(y, t, h, n):
    z = [S([a], prec=n + 1) for a in y]
    w = [S([b], prec=n + 1) for b in t]
    for i in range(n):
        f, g = physical(
            [S(row, prec=i + 1) for row in z], [S(row, prec=i + 1) for row in w]
        )
        q = h / (i + 1)
        for a, b, L, T in zip(z, w, f, g, strict=True):
            a[i + 1] = L[i] * q
            b[i + 1] = T[i] * q
    return z, w


def pmag(p, skip=0):
    return sum((abs(c) for c in p.coeffs()[skip:]), R(0)).upper()


def maximum(xs):
    return max(x.upper() for x in xs)


def size(row, skip=0):
    return sum((pmag(x, skip) ** 2 for x in row), R(0)).sqrt().upper()


def norms(row, skip=0):
    return size(row[:4], skip), size(row[4:8], skip), pmag(row[8], skip)


def defect(z, w, h):
    """Return polynomial centers, independent residuals and sup norms.

    In the first cell the operator on the left is k*s*d/ds, otherwise d/ds.
    """
    d = [Poly(sq(x, y).rsqrt().coeffs()) for x, y in gaps(z)]
    Y = [Poly(x.coeffs()) for x in z]
    T = [Poly(x.coeffs()) for x in w]
    for a in d:
        assert a[0] > 0
    D = maximum(pmag(q) for q in d) * R("1.000001")
    D = D.upper()
    eta = maximum(
        pmag(q * q * sq(x, y) - 1) for (x, y), q in zip(gaps(Y), d, strict=True)
    )
    assert eta < R("1e-10")
    F0, F1 = physical(Y, T, d)
    V = norms(Y)
    L = norms(T)
    # Algebraic error from substituting reciprocal lengths in center and
    # linear rows. D^5 is the highest inverse power used.
    alg = (1 + V[0]) ** 2 * (1 + L[0]) * (1 + D**5) * eta * 100
    if h is None:
        h = R(1)
        op = Poly([0, k])
    else:
        op = Poly([1])

    def residual(x, f):
        return norms([p.derivative() * op - q * h for p, q in zip(x, f, strict=True)])

    a, b = residual(Y, F0), residual(T, F1)
    y, p, v = L
    assert y * D < R(".0001")
    quad = (v * y, v * p / 2 + 20 * D**4 * y * y, v * v / 2 + D**3 * y * y)
    R0 = [(t + s + h * (o + alg)).upper() for t, s, o in zip(a, b, quad, strict=True)]
    return Y, T, D, V, L, R0


def propagate(y, V, L, D, h, r, e):
    cap = R(".0002") / D
    delta = L[2] + pmag(y[8], 1) + cap
    low = (y[8][0] - delta).lower()
    high = (y[8][0] + delta).upper()
    a = V[0] + L[0] + cap
    b = V[1] + L[1] + cap
    M = Matrix(
        [
            [-h * low, h, h * a, e[0]],
            [h * R("1.1") * D**3, h * high / 2, h * b / 2, e[1]],
            [h * R(".72") * D**2, 0, -h * low, e[2]],
            [0, 0, 0, 0],
        ]
    )
    z = M.exp() * Matrix([[x] for x in (*r, 1)])
    pad = (h * (abs(low) + abs(high))).exp()
    result = [z[j, 0].abs_upper() for j in range(3)]
    assert max(result) * pad < cap, (D, result, cap)
    return result, pad


def settle(y, t, r):
    rows = []
    err = list(r)
    for row in [y, t]:
        a = [p(1) for p in row]
        for i, (b, c) in enumerate([(0, 4), (4, 8), (8, 9)]):
            err[i] += sum(x.rad() for x in a[b:c])
        rows.append([x.mid() for x in a])
    return (*rows, [x.upper() for x in err])


def initial():
    z, w = start_series(25)
    y, t, D, V, L, e = defect(z, w, None)
    assert max(norms(y, 1)) + max(L) < R(".0001")
    # A priori bound for the three-component comparison near the rest point.
    s = maximum([e[0], e[1] / R(".78"), e[2] / R(".48")]) * 50
    assert s < R("1e-12") and k * 2 > R("2.3")
    return settle(y, t, [s] * 3)


def mesh(factor=F(1)):
    t = F(0)
    for v, q in (
        (8000, 6),
        (10600, 26),
        (11000, 45),
        (11200, 100),
        (11270, 250),
        (11300, 760),
        (11307, 1600),
        (11324, 3200),
        (11333, 1600),
        (11357, 760),
        (11440, 290),
        (11630, 105),
        (12000, 48),
        (13700, 29),
        (17000, 15),
        (44000, 10),
    ):
        end = F(v, 1000)
        count = int(-(-(end - t) * q // factor))
        h = (end - t) / count
        for j in range(count):
            yield t + (j + 1) * h, h
        t = end


def local_graph():
    c = (root2 * 5 / 6).sqrt() / 4
    om = (root2 * 7 / 12 - c * c).sqrt()
    a = (root2 * 29 / 12 + c * c).sqrt() - c
    b = a + 2 * c
    r = R(3).sqrt() / 2
    rows = []
    # Directional first-order ball series over the entire cube.
    for j in range(4):
        u, m, z, h = (S([R(0, R(1) / 800), int(i == j)], prec=2) for i in range(4))
        y = u + m
        p = a * u - b * m
        w = om * h - c * z
        x = (1 - y * y - z * z).sqrt()
        dx = -(p * y + w * z) / x
        speed = p * p + w * w + dx * dx
        d0 = (1 + x).rsqrt()
        dp = (1 - x / 2 + y * r).rsqrt()
        dm = (1 - x / 2 - y * r).rsqrt()
        v = ((d0 + dp + dm) / 3 - speed / 4).sqrt()
        g = ((dp**3 + dm**3) / 2 - d0**3) / 3
        u2 = (dm**3 - dp**3) * r / 3
        f = x * g + y * u2 + speed
        force = u2 - y * f - v * p / 2
        vert = -z * f - v * w / 2
        rows.append(
            [
                (force + b * p) / (a + b) - a * u,
                (a * p - force) / (a + b) + b * m,
                (vert + c * w) / om + om * z + c * h,
            ]
        )
    norm = [sum(abs(r[1]) for r in row) for row in zip(*rows, strict=True)]
    assert all(x < y / 20 for x, y in zip(norm, [a, b, c], strict=True))
    assert all(
        x < R(".06") * y
        for x, y in zip(norm, [a + R(1) / 8, b - R(1) / 8, c - R(1) / 8], strict=True)
    )
    assert a + b < R("3.74") and om + c < R("1.14")
    assert R(1) / 1600 / (1 - R(".06")) < R(1) / 1400
    return [x.abs_upper() for x in norm]


def shape(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (
        a * e + b * f - c * g - d * h,
        a * g + b * h + c * e + d * f,
        a * h - b * g + e * d - f * c,
    )


def contacts(P, T, E, domain):
    def box(x):
        return x(domain)

    y = [
        box(a) + R(0, pmag(b) + e)
        for a, b, e in zip(P, T, [E[0]] * 4 + [E[1]] * 4 + [E[2]], strict=True)
    ]
    X = P[:4]
    H = T[:4]
    h = size(H)
    e = E[0]
    n = box(shape(X, X)[2]) + R(
        0, 2 * pmag(shape(X, H)[2]) + h * h + e * (2 * size(X) + 2 * h + e)
    )
    w = 2 * shape(y[:4], y[4:8])[2] - 2 * y[8] * n

    lengths = [sq(x, z) for x, z in gaps(y)]
    return n, w, lengths


def cells(P, T, E):
    s = contacts(P, T, E, R(".5", ".5"))
    if not s[0].contains(0):
        return [s]
    return [contacts(P, T, E, R(R(2 * j + 1) / 16, R(1) / 16)) for j in range(8)]


def verify_contacts(states):
    letters = []
    j = 0
    assert states[0][0] > 0 and states[-1][0] < 0
    while j < len(states):
        if not states[j][0].contains(0):
            j += 1
            continue
        lo = j
        while states[j][0].contains(0):
            j += 1
        a, b = states[lo - 1][0], states[j][0]
        if (a > 0 and b > 0) or (a < 0 and b < 0):
            assert all(w > 0 for _, w, _ in states[lo:j]) or all(
                w < 0 for _, w, _ in states[lo:j]
            ), (lo, j)
            continue
        assert (a > 0 and b < 0) or (a < 0 and b > 0), (lo, j, a, b)
        possible = []
        for i in (0, 1, 2):
            if all(
                all(l[i] > l[k] for k in (0, 1, 2) if i != k)
                for _, _, l in states[lo:j]
            ):
                possible.append(3 - i)
        assert len(possible) == 1, (lo, j, possible)
        letters.append(str(possible[0]))
        s = 1 if states[j][0] > 0 else -1
        assert all(w * s > R(".0005") for _, w, _ in states[lo:j]), (lo, j)
    return "".join(letters)


def terminal(y, t, r, display=False):
    """Reconstruct the projection Y -> sphere only at the final cut."""
    a, p = y[:4], y[4:8]
    b, q = t[:4], t[4:8]
    X, Z = gaps([xi + R(0, abs(zi) / 2 + r[0]) for xi, zi in zip(a, b, strict=True)])[1]
    angle = R.atan2(Z, X) * 180 / R.pi() - 60
    assert angle > R("57.3805") and angle < R("57.3825")
    assert R(12) / 1400**2 * 180 / R.pi() < R(".0005")
    print("Turn in degrees before the short angular tail", angle)

    def norm(x):
        return sum(u * u for u in x).sqrt().upper()

    def err(x, u, e, y, v, f):
        return (norm(x) + norm(u) + e) * f + (norm(y) + norm(v)) * e + norm(u) * norm(v)

    z = shape(a, a)
    dz = [2 * u for u in shape(a, b)]
    ez = err(a, b, r[0], a, b, r[0])
    w = [2 * x - 2 * y[8] * n for x, n in zip(shape(a, p), z)]
    dw = [
        2 * (u + v - t[8] * n - y[8] * d)
        for u, v, n, d in zip(shape(a, q), shape(b, p), z, dz)
    ]
    ew = 2 * err(a, b, r[0], p, q, r[1]) + 2 * (
        (abs(y[8]) + abs(t[8]) + r[2]) * ez
        + r[2] * (norm(z) + norm(dz))
        + abs(t[8]) * norm(dz)
    )
    a0 = R(3).sqrt() / 2
    assert (
        a0 * z[1] - z[0] / 2 > R(".99") + norm(dz) + 2 * ez
        and y[8] > 1 + abs(t[8]) + r[2]
    )
    g = (root2 * 5 / 6).sqrt() / 4
    om = (root2 * 7 / 12 - g * g).sqrt()
    a = (root2 * 29 / 12 + g * g).sqrt() - g
    b = a + 2 * g

    def coordinates(v, w):
        X = -a0 * v[0] - v[1] / 2
        U = -a0 * w[0] - w[1] / 2
        return (
            (U + b * X) / (a + b),
            (a * X - U) / (a + b),
            v[2],
            (w[2] + g * v[2]) / om,
        )

    errs = (
        (ew + b * ez) * (a0 + R(".5")) / (a + b),
        (ew + a * ez) * (a0 + R(".5")) / (a + b),
        ez,
        (ew + g * ez) / om,
    )
    tab = list(zip(coordinates(z, w), coordinates(dz, dw), errs))
    if display:
        for c, d, e in tab:
            print("physical projection", float(c), float(d), float(e))

    def length(row):
        c, d, e = row
        return abs(c) + abs(d) / 2 + e

    def deriv(row):
        _, d, e = row
        return abs(d) + 2 * e

    u, m, z, d = tab
    assert length(m) < R(1) / 1600 and length(z) + length(d) < R(1) / 1600
    # The local graph bound in the analytic end test is q/(1-q) < 1/19.
    margin = -u[1] / 2 - abs(u[0]) - u[2] - length(m) / 19
    orientation = -u[1] - 2 * u[2] - (deriv(m) + deriv(z) + deriv(d)) / 19
    print("physical sign and derivative margins", float(margin), float(orientation))
    assert margin > R("7e-6") and orientation > R("1.4e-5")
    return tab


def run(n=48, factor=F(1), display=False):
    print("Local row bounds", *map(float, local_graph()))
    states = []
    y, t, r = initial()
    if display:
        print("start", max(r))
    for i, (end, f) in enumerate(mesh(factor)):
        h = R(f.numerator) / f.denominator
        z, w = step_series(y, t, h, n)
        P, T, D, V, L, e = defect(z, w, h)
        rr, pad = propagate(P, V, L, D, h, r, e)
        if display and (i % 25 == 0 or end == 44):
            print(
                i,
                round(float(end), 5),
                round(float(D), 6),
                max(float(x) for x in L),
                max(float(x) for x in e),
                max(map(float, rr)),
                flush=True,
            )
        states.extend(cells(P, T, [x * pad for x in rr]))
        assert D < 46 and (1 - R(".0005")) / D > R(".021")
        y, t, r = settle(P, T, rr)
    terminal(y, t, r, True)
    code = verify_contacts(states)
    print("Physical cells", i + 1, "contact tests", len(states), "word", code)
    assert code == "3213" + "2" * 7
    return y, t, r


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled. Remove -O and -OO.")
    initialize()
    run()
    print("Physical Jacobi audit passed")

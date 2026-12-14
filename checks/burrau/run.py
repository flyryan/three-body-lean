"""Burrau's Pythagorean release. Standalone rigorous enclosure.

Run with Python 3.12. Only integers enter the proof. See README.md for the
continuous-time estimates behind the tests. Failed tests raise exceptions
even if Python was started with -O.
"""

import json
from math import isqrt
from operator import mul

BITS = 160
S = 1 << BITS
N = 76
M = 17
STEP = 768
# All real quantities are integers divided by S, except D and products.
# Q and columns store columns first. J and Z store coefficient order first.


def require(b, message):
    if not b:
        raise ArithmeticError(message)


def up(a, b):
    """Ceiling of an exact quotient, with positive denominator."""
    return -((-a) // b)


def dot(x, y):
    return sum(map(mul, x, y))


def size(p):
    return sum(map(abs, p))


def tail(p, q, n):
    """Sum |p_i q_j| with i+j >= n. Lists may be longer or shorter."""
    j = len(q)
    v = z = 0
    for i, x in enumerate(p):
        while j > 0 and j + i > n:
            j -= 1
            v += abs(q[j])
        z += abs(x) * v
    return z


def conv(p, q, n):
    """Coefficient n, assuming each list goes through n."""
    return dot(p, q[n::-1])


def square(p, n):
    k = (n + 1) // 2
    return 2 * dot(p, p[n : n - k : -1]) + (0 if n % 2 else p[k] * p[k])


# Coordinates are B-A and C-A. The third edge is C-B.
def gravity(a, b, c):
    return -7 * a - 5 * b + 5 * c, -4 * a - 8 * b - 4 * c


def polynomial(q, v, H):
    """Cartesian Taylor predictor at time t+z*H/S. P,W have scale S,
    D has scale S^2. Compute coefficients through N-1 of D and W and
    through N+1 of P. All divisions in the predictor round down."""
    p = [[a, H * b // S] for a, b in zip(q, v)]
    p += [[b - a for a, b in zip(p[j], p[j + 2])] for j in (0, 1)]
    D = [[], [], []]
    W = [[], [], []]
    edges = list(zip(p[::2], p[1::2], D, W))
    H2 = H * H
    S3 = S**3
    for n in range(N):
        gx = []
        gy = []
        for x, y, d, w in edges:
            d.append(square(x, n) + square(y, n))
            if n == 0:
                w.append(isqrt(S**8 // d[0] ** 3))
            else:
                # 2 D W' + 3 D' W = 0 through order n-1, up to flooring.
                t = sum((2 * n + j) * d[j] * w[n - j] for j in range(1, n + 1))
                w.append((-t) // (2 * n * d[0]))
            gx.append(conv(x, w, n))
            gy.append(conv(y, w, n))
        a, b = gravity(*gx)
        c, d = gravity(*gy)
        den = S3 * (n + 1) * (n + 2)
        for j, f in enumerate((a, c, b, d)):
            p[j].append(H2 * f // den)
        for j in (0, 1):
            p[4 + j].append(p[2 + j][-1] - p[j][-1])
    return p, edges


def edge_bounds(x, y, d, w, H):
    """Pointwise gap, absolute discarded D mass, inverse-cube error,
    integrated force residual per coordinate. All bounds are outward."""
    extra = tail(x, x, N) + tail(y, y, N)
    var = size(d[1:]) + extra
    require(d[0] > var, "polynomial distance")
    a = isqrt(d[0] - var)
    b = isqrt(d[0] + var) + 1
    require(a > 0, "zero gap")
    t = tail(d, w, N) + extra * size(w)
    ew = up(b * (N * d[0] + 2 * t), a**3)
    loss = max(size(p) * ew + up(tail(p, w, N), N + 1) for p in (x, y))
    return a, extra, ew, up(H * H * loss, S**3)


def edge_jacobian(x, y, d, w, H, a, extra, ew):
    """h^2 times the 2-by-2 derivative of X/|X|^3 on one edge.
    Return three polynomial entries and the maximum integral error."""
    D = d[:M]
    eD = size(d[M:]) + extra
    H2 = H * H
    S2 = S * S
    parts = []
    worst = 0
    for p, q, diag in ((x, x, True), (x, y, False), (y, y, True)):
        B = [(D[k] if diag else 0) - 3 * conv(p, q, k) for k in range(M)]
        eB = (eD if diag else 0) + 3 * tail(p, q, M)
        J = []
        for k in range(M):
            num = H2 * conv(B, w, k) - S2 * dot(D[1 : k + 1], J[::-1])
            J.append(num // (D[0] * S2))
        tDJ = tail(D, J, M) + eD * size(J)
        tBW = tail(B, w, M) + eB * size(w)
        err = M * D[0] + up(tDJ + up(H2 * tBW, S2), M + 1)
        err += up(H2 * (size(B) + eB) * ew, S2)
        worst = max(worst, up(err, a * a))
        parts.append(J)
    return parts, worst


def jacobian(edges, H, estimates):
    """Scale by h^2 here, so the tangent recurrence uses the unit interval."""
    a, b, c = [edge_jacobian(*e, H, *r[:3]) for e, r in zip(edges, estimates)]
    err = 44 * max(a[1], b[1], c[1])
    # Blocks: -7A-5C, -5B+5C in the first row of blocks,
    # -4A+4C, -8B-4C in the second. Each edge matrix is symmetric.
    J = []
    for j in range(M):
        rows = []
        for i, k in ((0, 1), (1, 2)):
            row1 = []
            row2 = []
            for entry in (i, k):
                u, v, w = (r[0][entry][j] for r in (a, b, c))
                row1.append(-7 * u - 5 * w)
                row2.append(-4 * u + 4 * w)
            for entry in (i, k):
                _, v, w = (r[0][entry][j] for r in (a, b, c))
                row1.append(-5 * v + 5 * w)
                row2.append(-8 * v - 4 * w)
            rows.append((row1, row2))
        J.append((rows[0][0], rows[1][0], rows[0][1], rows[1][1]))
    return J, err


def tangent(J, err, Q, H, prev):
    """Z linearly transports the eight columns of Q in scaled coordinates.
    Its equation is Z'' = J Z. Return terminal columns, polynomial bound,
    integrated error per entry, including the initial derivative rounding."""
    Z = [
        list(zip(*(c[:4] for c in Q))),
        [tuple(x * H // prev for x in row) for row in zip(*(c[4:] for c in Q))],
    ]
    for n in range(M):
        den = S * (n + 1) * (n + 2)
        t = [[0] * 8 for _ in range(4)]
        for j in range(n + 1):
            a, b, c, d = Z[n - j]
            for k, (p, q, r, s) in enumerate(J[j]):
                y = t[k]
                for i in range(8):
                    y[i] += p * a[i] + q * b[i] + r * c[i] + s * d[i]
        Z.append([[x // den for x in row] for row in t])
    ja = [max(map(size, u)) for u in J]
    za = [max(abs(x) for row in u for x in row) for u in Z]
    bound = sum(za)
    loss = 1 + M * (M + 3) // 2 + up(err * bound + up(tail(ja, za, M), M + 1), S)
    P = [[sum(z[k][i] for z in Z) for i in range(8)] for k in range(4)]
    V = [[8 * sum(n * z[k][i] for n, z in enumerate(Z)) for i in range(8)] for k in range(4)]
    return list(zip(*(P + V))), bound, loss


def basis(columns, radii):
    """Propose near-orthogonal columns. Only the subsequent test is trusted."""
    order = sorted(range(8), key=lambda i: -(radii[i] ** 2) * dot(columns[i], columns[i]))
    U = []
    for j in order:
        y = columns[j]
        for x in U:
            b = dot(x, y)
            y = [v - ((u * b) >> (2 * BITS)) for v, u in zip(y, x)]
        n = isqrt(dot(y, y))
        require(n > 0, "singular proposed frame")
        U.append([v * S // n for v in y])
    return U


def rebox(columns, radii, eq, ev):
    """Cover the images of a parallelepiped plus a rectangular remainder.
    Norm of I-U^t U < 1/2 justifies the inverse via a geometric series."""
    U = basis(columns, radii)
    S2 = S * S
    eta = max(
        sum(abs(dot(x, y) - (S2 if i == j else 0)) for j, y in enumerate(U))
        for i, x in enumerate(U)
    )
    require(2 * eta < S2, "ill-conditioned frame")
    b = []
    for x in U:
        e = (size(x[:4]) * eq + size(x[4:]) * ev) * S
        b.append(up(e + sum(abs(dot(x, y)) * r for y, r in zip(columns, radii)), S2))
    add = up(2 * eta * max(b), S2)
    return U, [t + add for t in b]


def step(q, v, Q, radii, prev, H):
    """Cover all real times of the panel and enclose the state at its end."""
    p, edges = polynomial(q, v, H)
    cert = [edge_bounds(*e, H) for e in edges]
    gap = min(c[0] for c in cert)
    safe = gap * 63 // 64
    require(132 * H * H * S <= safe**3, "force derivative")
    base = 1 + N * (N + 3) // 2 + 17 * max(c[3] for c in cert)
    J, err = jacobian(edges, H, cert)
    columns, bound, loss = tangent(J, err, Q, H, prev)
    budget = sum(radii)
    disp = up(bound * budget, S)
    nonlin = up(800 * H**2 * disp**2 * S, safe**4)
    rad = 2 * (base + up(loss * budget, S) + nonlin)
    require(3 * (disp + rad) < gap - safe, "position tube")
    u = [sum(x) for x in p[:4]]
    w = [sum(j * coefficient for j, coefficient in enumerate(x)) * S // H for x in p[:4]]
    frame, widths = rebox(columns, radii, rad, 8 * rad + up(8 * H, S))
    return u, w, frame, widths, 8 * H, safe


def choose(q):
    """Propose a time step, subject to the tests in step()."""
    a, b, c, d = q
    r2 = min(a * a + b * b, c * c + d * d, (c - a) ** 2 + (d - b) ** 2)
    return isqrt(r2 * isqrt(r2) // (STEP * S))


def endpoint(q, v, Q, radii, prev):
    """Exit boxes for C-B and A-(4B+5C)/9, then their velocities."""
    ve = up(sum(radii) * max(abs(x) for c in Q for x in c[4:]), prev)
    qe = up(sum(radii) * max(abs(x) for c in Q for x in c[:4]), S)

    # Boxes are in hundredths. Relative errors grow by at most two for
    # C-B and at most one for A minus the binary center of mass.
    def within(x, d, e, low, high):
        require(low * d * S <= 100 * (x - d * e) and 100 * (x + d * e) <= high * d * S, "exit")

    for p, e, boxes in [
        (q, qe, [(-87, -85), (12, 14), (1000, 1100), (3100, 3200)]),
        (v, ve, [(-200, -198), (68, 70), (70, 80), (210, 230)]),
    ]:
        a, b, c, d = p
        for u, den, en, box in zip(
            (c - a, d - b, -4 * a - 5 * c, -4 * b - 5 * d),
            (1, 1, 9, 9),
            (2 * e, 2 * e, e, e),
            boxes,
        ):
            within(u, den, en, *box)
    return qe, ve


def check():
    # G=1, masses 3,4,5. A=(1,3), B=(-2,-1), C=(1,-1).
    # Initial B-A and C-A are exact, all bodies at rest.
    q = [-3 * S, -4 * S, 0, -4 * S]
    v = [0] * 4
    Q = [[S * int(i == j) for j in range(8)] for i in range(8)]
    radii = [0] * 8
    t = 0
    n = 0
    prev = 8 * choose(q)
    min_gap = S
    while t < 72 * S:
        H = min(choose(q), 72 * S - t)
        require(H > 0, "step size")
        q, v, Q, radii, prev, gap = step(q, v, Q, radii, prev, H)
        min_gap = min(min_gap, gap)
        t += H
        n += 1
    require(t == 72 * S and 2500 * min_gap >= S, "complete collision-free interval")
    qe, ve = endpoint(q, v, Q, radii, prev)
    return n, min_gap, qe, ve


if __name__ == "__main__":
    panels, minimum, eq, ev = check()
    # Exact lower and upper bounds, respectively, as multiples of 2^-BITS.
    print(
        "panels",
        panels,
        "denominator",
        S,
        "distance_floor",
        minimum,
        "position_error",
        eq,
        "velocity_error",
        ev,
    )
    # The verified exit box implies permanent escape by the proof in README.md.
    print(json.dumps({"interval": ["1", "1"]}))

"""A spatial box of escaping starts near Burrau's Pythagorean triangle.

Python 3.12, standard library only. All inequalities use integers or exact
fractions. The default keeps signed initial perturbations separate from
the enclosure of the residual. --plain recomputes with a single frame.
No proved conclusion is drawn from an unsuccessful computation.
"""

import json
import sys
from dataclasses import dataclass
from fractions import Fraction as F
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


S2 = S * S


def choose(q):
    """Propose a time step, subject to the tests in step()."""
    a, b, c, d = q
    r2 = min(a * a + b * b, c * c + d * d, (c - a) ** 2 + (d - b) ** 2)
    return isqrt(r2 * isqrt(r2) // (STEP * S))


def vertical(edges, H, estimates):
    """The third diagonal entry in Dg(x,y,0) is (x²+y²)^(-3/2).
    All off-block entries are zero. Enclose its discarded integral in ticks.
    """
    entries = []
    worst = 0
    for edge, est in zip(edges, estimates):
        w = edge[-1]
        ew = est[2]
        entries.append([H * H * c // S2 for c in w[:M]])
        ee = M + up(H * H * (ew + up(size(w[M:]), M + 1)), S2)
        worst = max(worst, ee)
    matrix = [
        ((-7 * a - 5 * c, -5 * b + 5 * c), (-4 * a + 4 * c, -8 * b - 4 * c))
        for a, b, c in zip(*entries)
    ]
    return matrix, 22 * worst


def tangent(J, err, Q, H, prev):
    """Keep separate first variations of each edge, including C-B."""
    d = len(Q) // 2
    require(d in (2, 4) and len(J) == M and len(Q) == 2 * d, "dimensions")
    Z = [
        list(zip(*(c[:d] for c in Q))),
        [tuple(x * H // prev for x in row) for row in zip(*(c[d:] for c in Q))],
    ]
    for n in range(M):
        den = S * (n + 1) * (n + 2)
        t = [[0] * (2 * d) for _ in range(d)]
        for j in range(n + 1):
            if d == 2:
                a, b = Z[n - j]
                for k, (p, q) in enumerate(J[j]):
                    u = t[k]
                    for i in range(4):
                        u[i] += p * a[i] + q * b[i]
            else:
                a, b, c, w = Z[n - j]
                for k, (p, q, r, s) in enumerate(J[j]):
                    u = t[k]
                    for i in range(8):
                        u[i] += p * a[i] + q * b[i] + r * c[i] + s * w[i]
        Z.append([[x // den for x in row] for row in t])
    ja = [max(map(size, u)) for u in J]
    loss = []
    for i in range(2 * d):
        za = [max(abs(row[i]) for row in u) for u in Z]
        loss.append(
            1 + M * (M + 3) // 2 + up(err * sum(za) + up(tail(ja, za, M), M + 1), S)
        )
    u = d // 2
    variation = []
    for k in range(3 * u):
        if k < d:
            variation.append([sum(abs(z[k][i]) for z in Z) for i in range(2 * d)])
        else:
            variation.append(
                [sum(abs(z[k - u][i] - z[k - d][i]) for z in Z) for i in range(2 * d)]
            )
    P = [[sum(z[k][i] for z in Z) for i in range(2 * d)] for k in range(d)]
    V = [
        [8 * sum(n * z[k][i] for n, z in enumerate(Z)) for i in range(2 * d)]
        for k in range(d)
    ]
    return list(zip(*(P + V))), variation, loss


def eye(d):
    return [[S * int(i == j) for i in range(d)] for j in range(d)]


def basis(columns, radii):
    # The proposed basis is accepted only after checking the Gram matrix.
    order = sorted(
        range(len(radii)), key=lambda i: -(radii[i] ** 2) * dot(columns[i], columns[i])
    )
    U = []
    for j in order:
        y = columns[j]
        for x in U:
            b = dot(x, y)
            y = [v - (u * b // S2) for v, u in zip(y, x)]
        n = isqrt(dot(y, y))
        require(n > 0, "singular proposed frame")
        U.append([v * S // n for v in y])
    return U


@dataclass
class Block:
    frame: list
    bound: list
    loss: list
    eta: int
    scales: list
    transfer: list

    @classmethod
    def make(cls, proposal, radii):
        columns, bound, loss = proposal
        frame = basis(columns, radii)
        d = len(columns) // 2
        eta = max(
            sum(abs(dot(x, y) - (S2 if i == j else 0)) for j, y in enumerate(frame))
            for i, x in enumerate(frame)
        )
        require(2 * eta < S2, "ill-conditioned frame")
        scales = [(S * size(x[:d]), S * size(x[d:])) for x in frame]
        transfer = [[abs(dot(x, y)) for y in columns] for x in frame]
        return cls(frame, bound, loss, eta, scales, transfer)

    def shift(self, radii, eq, ev):
        b = [
            up(i * eq + j * ev + dot(row, radii), S2)
            for (i, j), row in zip(self.scales, self.transfer)
        ]
        add = up(2 * self.eta * max(b), S2)
        return [t + add for t in b]


def planar_field(q, v, H):
    """Enclose the direction (h*v,8*h²*f(q)). Output units of 1/S."""
    a, b, c, d = q
    acc = []
    err = 0
    gaps = []
    for x, y in ((a, b), (c, d), (c - a, d - b)):
        r = isqrt(x * x + y * y)
        require(r > 0, "frame radius")
        gaps.append(r)
        row = []
        for u in (x, y):
            z = H * H * S * u
            row.append(z // r**3)
            err = max(err, 1 + up(abs(z) * ((r + 1) ** 3 - r**3), (r + 1) ** 3 * r**3))
        acc.append(row)
    p, w = gravity(*(r[0] for r in acc))
    q1, w1 = gravity(*(r[1] for r in acc))
    return [H * x // S for x in v] + [8 * x for x in (p, q1, w, w1)], 8 * 17 * err, gaps


def projector(cols, flow, k):
    """Project away a large part of the time-shift direction; the fraction
    is a heuristic. Only the resulting integer shifts are used for proof.
    """
    d = dot(flow, flow)
    require(d > 0, "stationary")
    coeff = [(-S * (k - 1) * dot(x, flow)) // (d * k) for x in cols]
    return [
        [x + t * c // S for x, t in zip(row, flow)] for c, row in zip(coeff, cols)
    ], coeff


def reach(columns, radii, trunc):
    """Componentwise widths, position then 8h times velocity, in ticks."""
    im = [up(dot([abs(x) for x in row], radii), S) for row in zip(*columns)]
    d = len(im) // 2
    require(2 * d == len(im) and len(columns) == len(radii), "image dimensions")
    return max(im[:d]) + trunc[0], max(im[d:]) + trunc[1]


def maxima(plane, vert, xy, z, gaps, safe):
    """Linear displacement per edge and coefficient derivative defects."""
    loss = up(max(dot(plane.loss, xy), dot(vert.loss, z)), S)
    dx = [up(dot(c, xy), S) for c in plane.bound]
    dz = [up(dot(c, z), S) for c in vert.bound]
    sq = [dx[i + i] ** 2 + dx[i + i + 1] ** 2 + dz[i] ** 2 for i in range(3)]
    slack = min(gaps[i] - safe[i] - isqrt(sq[i]) - 1 for i in range(3))
    return loss, sq, slack


def rowmax(a, b, c):
    return max(7 * a + 5 * b + 5 * c, 4 * a + 8 * b + 4 * c)


@dataclass
class Shift:
    plane: object
    vert: object
    H: int
    base: int
    gaps: list
    safe: list
    raw: list
    clock: list
    flow: list
    force_error: int
    last: list
    zraw: list

    def apply(self, xy, z, clocked):
        H, gaps, safe = self.H, self.gaps, self.safe
        loss, sq, slack = maxima(self.plane, self.vert, xy, z, gaps, safe)
        nonlin = rowmax(*(up(3 * H * H * a * S, b**4) for a, b in zip(sq, safe)))
        g = min(safe)
        c = g**3
        rad = up((self.base + loss + nonlin + 1) * c, c - 80 * H * H * S)
        require(4 * rad < slack, "panel margin")
        ev = 8 * rad + up(8 * H, S)
        xq, xv = reach(self.raw, xy, (rad, ev))
        # vert.transfer alone is rotated. Use the pre-rotation columns below.
        zq, zv = reach(self.zraw, z, (rad, ev))
        eq0, ev0 = max(xq, zq), max(xv, zv)
        change = up(dot(list(map(abs, self.clock)), xy), S)
        require(4 * change <= S, "positive duration")
        # q*,v* at the nominal right endpoint. The shifted path is covered by
        # a first-exit test with the same safe gap as on the panel.
        am = up(17 * S * H**2, g * g)
        speed = 1 + up(ev0, 8) + up(am * change, S)
        reachq = eq0 + up(change * (max(map(abs, self.flow[:4])) + speed), S)
        require(
            4 * reachq < min(a - b for a, b in zip(self.last, safe)), "shift margin"
        )
        remq = up(change * speed, S)
        remv = up(change * (self.force_error + up(8 * 80 * H**2 * S * reachq, c)), S)
        model = up(sum(xy), S)
        new = (
            self.plane.shift(xy, rad + remq + model, ev + remv + model),
            self.vert.shift(z, rad + remq, ev + remv),
        )
        return (*new, clocked + up(H * change, S)), (
            reachq,
            rad,
            nonlin,
            loss,
            remq,
            remv,
            change,
        )


def linear(J, err, frame, H, prev):
    """Transport one or two groups through exactly the same linear polynomial."""
    if isinstance(frame, tuple):
        A, B = (tangent(J, err, f, H, prev) for f in frame)
        return (A[0] + B[0], [a + b for a, b in zip(A[1], B[1])], A[2] + B[2])
    return tangent(J, err, frame, H, prev)


@dataclass
class Decomposition:
    """A signed linear image of the initial errors plus a fresh remainder box."""

    frame: tuple
    bound: list
    loss: list
    base: Block

    @classmethod
    def make(cls, prop, radii):
        old, bnd, loss = prop
        m = len(old) // 2
        base = Block.make((old[m:], bnd, loss), radii[m:])
        return cls((old[:m], base.frame), bnd, loss, base)

    def shift(self, radii, eq, ev):
        j = len(self.frame[0])
        return radii[:j] + self.base.shift(radii[j:], eq, ev)


def start(d, h):
    y = eye(d)
    for j in range(d // 2, d):
        y[j][j] = h
    return y, eye(d)


def energy(bits):
    e = F(1, 1 << bits)
    high = 18 * e * e - 12 / (5 + 4 * e) - 15 / (4 + 4 * e) - 20 / (3 + 4 * e)
    require(high <= -F(64, 5), "energy")
    return high


def U(r):
    return F(4, 9) / (r - F(2, 3)) + F(5, 9) / (r + F(8, 15))


def coast():
    top = F(9, 2)
    elapsed = 0
    for v in (274, 257, 247, 241, 236, 233, 231, 229):
        top += F(55, 16)
        speed = F(v, 100)
        require(speed**2 <= F(9, 2) + F(24, 1) / top, "speed bound")
        elapsed += F(55, 16) / speed
    require(top == 32 and elapsed < F(57, 5), "arrival at 32")
    require(F(20, 1) / (F(64, 5) + F(9, 8) * F(9, 2)) < F(9, 8), "locked pair")
    require(
        F(67, 200) - F(9, 4) * F(9, 8) ** 2 / (F(21, 10) * (F(47, 10) - F(2, 3)) ** 2)
        > F(1, 4),
        "binary spin",
    )
    return elapsed


def early(q, v, eq, ev, nominal, clocked):
    # q=(B-A,C-A). x=C-B and y=A-(4B+5C)/9.
    # Outer integer arrays represent nine times the physical vector.
    require(0 < nominal - clocked and 5 * (nominal + clocked) <= 303 * S, "exit time")
    x = [q[2] - q[0], q[3] - q[1], 0]
    u = [v[2] - v[0], v[3] - v[1], 0]
    y = [-4 * q[0] - 5 * q[2], -4 * q[1] - 5 * q[3], 0]
    w = [-4 * v[0] - 5 * v[2], -4 * v[1] - 5 * v[3], 0]
    upper = sum((abs(a) + 2 * eq) ** 2 for a in x)
    require(25 * upper < 36 * S * S, "inner radius")
    jmin = (
        abs(x[0] * u[1] - x[1] * u[0])
        - 2 * eq * size(u)
        - 2 * ev * size(x)
        - 8 * eq * ev
    )
    require(200 * jmin >= 67 * S * S, "inner spin")
    lo = isqrt(sum(max(abs(a) - 9 * eq, 0) ** 2 for a in y)) // 9
    hi = up(isqrt(sum((abs(a) + 9 * eq) ** 2 for a in y)) + 1, 9)
    numer = dot(y, w) - 9 * eq * size(w) - 9 * ev * size(y) - 243 * eq * ev
    require(10 * lo > 47 * S and numer > 0, "outer radius and orientation")
    speed = numer // (81 * hi)
    C = F(speed, S) ** 2 - 24 * U(F(lo, S))
    require(2 * C >= 9, "outer speed")
    return (
        nominal,
        clocked,
        eq,
        ev,
        lo,
        hi,
        speed,
        isqrt(upper) + 1,
        jmin,
        C.numerator * S // C.denominator,
    )


def window(data, report=True):
    S = data["scale"]
    t = data["t"]
    spread = data["spent"]
    require(
        S > 0 and 0 < t - spread <= t + spread and 5 * (t + spread) <= 303 * S, "time"
    )
    require(2500 * data["min_gap"] >= S, "gap")
    d = data["eq"]
    e = data["ev"]
    require(d >= 0 and e >= 0, "errors")

    def x(v):
        a, b, c, w = v
        return [c - a, w - b, 0]

    def y(v):
        a, b, c, w = v
        return [-4 * a - 5 * c, -4 * b - 5 * w, 0]

    # The tests below specialize to Snapshot in SpaceEarlySnapshot.lean.
    bounds = [
        ("x", x(data["q"]), 2 * d, 1, 10000, [(-3359, -3356), (1599, 1602), (-1, 1)]),
        ("y", y(data["q"]), 9 * d, 9, 1000, [(1629, 1630), (4448, 4449), (-1, 1)]),
        (
            "u",
            x(data["v"]),
            2 * e,
            1,
            1000,
            [(5441, None), (-1583, None), (None, None)],
        ),
        ("v", y(data["v"]), 9 * e, 9, 1000, [(1006, None), (2954, None), (-1, 1)]),
    ]
    for key, center, gap, factor, unit, tests in bounds:
        for i, (a, (lo, hi)) in enumerate(zip(center, tests)):
            require(
                lo is None or unit * (a - gap) >= lo * factor * S, f"{key}{i} lower"
            )
            require(
                hi is None or unit * (a + gap) <= hi * factor * S, f"{key}{i} upper"
            )
            if report:
                print(
                    key + str(i),
                    int((a - gap) * 10**7 // (factor * S)),
                    int(-(-(a + gap) * 10**7 // (factor * S))),
                    "x 10^-7",
                )
    if report:
        print(
            "sign-insensitive time",
            (t - spread) * 10**7 // S,
            -(-(t + spread) * 10**7 // S),
            "x 10^-7",
        )
        print("PASS snapshot")


def certify(bits, plain=False, projection=256):
    """Integrate until the nominal clock reaches 60.59, rounded upward."""
    require(16 <= bits <= BITS and projection >= 1, "parameters")
    energy(bits)
    coast()
    q = [-3 * S, -4 * S, 0, -4 * S]
    v = [0] * 4
    nominal = steps = spent = 0
    prev = 8 * choose(q)
    # Relative coordinates attain twice the individual absolute input error.
    err = 2 * (S >> bits)
    if plain:
        box = Block
        Q, R = eye(8), eye(4)
        ev = up(prev * err, S)
        xy, z = [err] * 4 + [ev] * 4, [err] * 2 + [ev] * 2
    else:
        box = Decomposition
        Q, R = start(8, prev), start(4, prev)
        xy, z = [err] * 8 + [0] * 8, [err] * 4 + [0] * 4
    gap = S
    largest_change = 0
    limit = up(6059 * S, 100)
    while nominal < limit:
        H = min(choose(q), limit - nominal)
        require(H > 0, "step")
        p, edges = polynomial(q, v, H)
        cert = [edge_bounds(*e, H) for e in edges]
        gaps = [c[0] for c in cert]
        safe = [a * 63 // 64 for a in gaps]
        require(160 * H * H * S <= min(safe) ** 3, "contraction")
        base = 1 + N * (N + 3) // 2 + 17 * max(c[3] for c in cert)
        q = [sum(x) for x in p[:4]]
        v = [sum(j * coef for j, coef in enumerate(x)) * S // H for x in p[:4]]
        J, loss = jacobian(edges, H, cert)
        raw, db, fees = linear(J, loss, Q, H, prev)
        flow, ferr, last = planar_field(q, v, H)
        projected, clock = projector(raw, flow, projection)
        plane = box.make((projected, db, fees), xy)
        Jz, loss_z = vertical(edges, H, cert)
        zz = linear(Jz, loss_z, R, H, prev)
        vert = box.make(zz, z)
        shift = Shift(
            plane, vert, H, base, gaps, safe, raw, clock, flow, ferr, last, zz[0]
        )
        (xy, z, spent), stats = shift.apply(xy, z, spent)
        largest_change = max(largest_change, stats[-1])
        Q, R, prev = plane.frame, vert.frame, 8 * H
        gap = min(gap, min(safe))
        nominal += H
        steps += 1
    require(nominal == limit and 2500 * gap >= S, "interval clearance")
    qe, ve = reach(Q if plain else Q[0] + Q[1], xy, (0, 0))
    zq, zv = reach(R if plain else R[0] + R[1], z, (0, 0))
    eq, ev = max(qe, zq), up(max(ve, zv) * S, prev)
    margin = early(q, v, eq, ev, nominal, spent)
    result = {
        "count": steps,
        "scale": S,
        "k": bits,
        "projection": projection,
        "t": nominal,
        "spent": spent,
        "eq": eq,
        "ev": ev,
        "q": q,
        "v": v,
        "min_gap": gap,
        "max_phase": largest_change,
        "bounds": margin,
    }
    window(result, False)
    return result


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--plain"]), "usage: run.py [--plain]")
    simple = len(sys.argv) > 1
    output = certify(68 if simple else 55, simple)
    print(json.dumps(output, sort_keys=True))

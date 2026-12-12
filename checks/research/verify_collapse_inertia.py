"""Exact exceptional coefficient checks for Theorems Y and Z and a separate Newton series test."""

import mpmath as mp
import sympy as s
from sympy import Rational as Q

X, Y, E, L = s.symbols("X Y E L")


N = s.Symbol("N")
HALF = 26 * L**2 + 5 * L - 3


def quadratic(v):
    a, b = s.fraction(s.cancel(v))
    return s.rem(a * s.invert(b, HALF, L), HALF, L)


def jet(q, rho, axis, deg, mu=0, cx=X, cy=Y, red=False, mixed=False):
    """Projected shape equation with optional quadratic field and moment reductions."""
    n = deg
    z = Q(0)
    one = Q(1)
    h = Q(1, 2)
    P = 1 - q
    D = q - P
    Cx = 2 * P * cx / D
    Cy = 2 * q * cy / D
    K = (3 * q / 2, 3 * P / 2)
    t = K[axis]
    if mixed:
        p = HALF
        Cx, Cy = map(quadratic, (Cx, Cy))
    elif rho == L:
        p = L * L + L / 2 - K[axis]
    low_order = 3 if mixed else 1
    if red:
        y2 = ((2 * q - 1) ** 2 - (3 - 4 * q) * cx**2) / (4 * q - 1)
        if mixed:
            y2 = quadratic(y2)

    def work(v):
        v = s.expand(v)
        if rho == L:
            v = s.rem(v, p, L)
        if red:
            v = s.rem(v, cy**2 - y2, cy)
            if mixed:
                v = s.rem(v, p, L)
        return s.expand(v)

    def inv(i, k):
        if mixed:
            return quadratic(1 / ((i * rho + h) * (i * rho) - K[k]))
        if rho != L:
            return 1 / ((i * rho + h) * (i * rho) - K[k])
        a, b = i * i * t - K[k], Q(i - i * i, 2)
        return (a - b / 2 - b * L) / (a * a - a * b / 2 - b * b * t)

    def pr(u, v):
        a, b, c = u
        r, x, y = v
        w = x * c + y * b
        return tuple(
            map(
                work,
                (
                    a * r + q * b * x + P * c * y,
                    a * x
                    + r * b
                    + b * x * (-2 * cx + Cx / 2)
                    + w * (-cy + Cy / 2)
                    - c * y * Cx / 2,
                    a * y
                    + r * c
                    + b * x * Cy / 2
                    + w * (-cx - Cx / 2)
                    + c * y * (-2 * cy - Cy / 2),
                ),
            )
        )

    def init(v):
        return [v] + [z] * n

    def power(B, S, p, i):
        val = [z] * 3
        for j in range(1, i + 1):
            c = (p + 1) * j - i
            for k, w in enumerate(pr(B[j], S[i - j])):
                val[k] += c * w / i
        S[i] = tuple(map(work, val))

    def conv(a, b, i):
        return sum((a[j] * b[i - j] for j in range(i + 1)), z)

    x, y = init(z), init(z)
    if mixed:
        x[2] = one
        y[3] = N
    else:
        (x, y)[axis][1] = one
    g = init(one)
    ang = init(z)
    left = init(z)
    right = init(z)
    M = init(z)
    U = init(z)
    A = init((z, z, z))
    I = init((one, z, z))
    J = init((one, z, z))
    F = init(z)
    for i in range(1, n + 1):
        g[i] = (
            -work(
                conv(x, x, i)
                + conv(y, y, i)
                + sum(g[k] * g[i - k] for k in range(1, i))
            )
            / 2
        )
        e = E if i == mu else z
        for count in range(1 if i <= low_order or i == n else 2):
            A[i] = (z, x[i] + cx * g[i], y[i] + cy * g[i])
            power(A, I, -h, i)
            power(A, J, -3 * h, i)
            U[i] = I[i][0]
            left[i], right[i] = work(q * J[i][1]), work(P * J[i][2])
            ang[i] = work(
                conv(x, left, i)
                + conv(y, right, i)
                + cx * conv(g, left, i)
                + cy * conv(g, right, i)
            )
            F[i] = work(U[i] + 2 * e)
            M[i] = (
                work(F[i] * quadratic(1 / (1 + i * rho)))
                if mixed
                else work(F[i] / (1 + i * rho))
                if rho != L
                else work(F[i] * (1 - i * h - i * L) / (1 - i * h - i * i * t))
            )
            if i <= low_order or i == n or count:
                break
            for k, (v, f) in enumerate(((x, left), (y, right))):
                rhs = -f[i] + conv(v, ang, i)
                for j in range(1, i):
                    u = (i - j) * rho
                    rhs -= v[i - j] * (
                        (u * u + u * h + u * h * j * rho - 4) * M[j]
                        + 4 * (U[j] + (E if j == mu else z))
                    )
                v[i] = work(rhs * inv(i, k))
    return F, x, y


def exact():
    q = Q(4, 13)
    f, _, _ = jet(q, L, 1, 7, 0, X, Y, True)
    assert f[3] == 0
    factors = [s.cancel(f[i] / Y) for i in (5, 7)]

    def mod17(f):
        p = s.Poly(f, L, X, domain="QQ")
        assert p.degree(L) <= 1
        out = 0
        for (i, j), c in p.terms():
            out += int(c.p) * pow(int(c.q), -1, 17) * 15**i * X**j
        return s.Poly(out, X, modulus=17)

    assert (26 * 15**2 + 13 * 15 - 27) % 17 == 0
    lo, hi = map(mod17, factors)
    assert lo.as_expr() == X**2 - 8 and hi.as_expr() == -5 * X**4 - 6 * X**2 + 5
    assert hi.rem(lo).as_expr() == -6
    # Also compute the resultant over the original quadratic field.
    field = 26 * L**2 + 13 * L - 27
    assert s.discriminant(field, L) == 2977 and not s.sqrt(2977).is_rational
    res = s.resultant(*factors, X)
    assert s.rem(res, field, L) != 0

    g, _, _ = jet(Q(5, 27), Q(1, 3), 0, 5, 3, X, Y, True)
    assert g[3] == 2 * E + 445 * X / 1377
    assert s.expand(g[5] + 10 * (9639 * E - 1762336 * X**3 + 4559 * X) / 3383289) == 0
    assert (
        s.cancel(
            2 * g[5].subs(E, 0)
            - g[5].coeff(E) * g[3].subs(E, 0)
            - 10 * X * (3524672 * X**2 - 6003) / 3383289
        )
        == 0
    )
    assert Q(289, 1647) > Q(6003, 3524672)
    p, _, _ = jet(Q(1, 3), Q(1, 2), 0, 6, 2, 0, Y, True)
    H, U, V = s.symbols("H U V")

    def conv(i, T):
        return s.cancel(T ** (i // 2) * p[i].subs(E, (H / T - p[2].subs(E, 0)) / 2))

    def diff(i):
        return s.cancel((conv(i, U) - conv(i, V)) / (U - V))

    assert p[2] == 2 * E + Q(1, 8) and p[3] == p[5] == 0
    assert s.expand(conv(4, U) + 3 * U * (8 * H - 83 * U) / 640) == 0
    assert (
        s.expand(
            conv(6, U) - U * (62208 * H**2 - 1086696 * H * U + 2959213 * U**2) / 4838400
        )
        == 0
    )
    h = s.solve(diff(4), H)[0]
    assert h == 83 * (U + V) / 8
    assert (
        s.expand(
            4838400 * diff(6).subs(H, h) + 1619150 * (U**2 + V**2) + 6197513 * U * V
        )
        == 0
    )
    print("Y exact coefficients, resultant, reduction and divided differences passed")
    # Z fourth powers resolving single-coordinate ambiguities.
    assert (
        s.expand(
            17236071052928 * f[4]
            - 3
            * (
                (1505534620720 * L + 10469782694124) * X**2
                - 80732140242 * L
                + 89840911131
            )
        )
        == 0
    )
    assert s.expand(12690432 * g[4] - 14648801 * X**2 - 306153) == 0
    t, _, _ = jet(Q(1, 4), L, 0, 4)
    assert (
        s.expand(
            17713152 * t[4]
            - (17278736 * L + 32001492) * X**2
            - (50325648 * L + 44871012) * Y**2
            + 211420 * L
            + 429567
        )
        == 0
    )
    # Z1.
    m, _, _ = jet((4 + 2 * L) / 13, L, 0, 9, red=True, mixed=True)
    c, d = m[6].coeff(X), m[6].coeff(N, 2)
    j = m[7].coeff(Y).coeff(N)
    k, h = m[8].coeff(X, 2), m[8].coeff(X).coeff(N, 2)
    u, v = m[9].coeff(Y).coeff(N).coeff(X), m[9].coeff(Y).coeff(N, 3)
    assert s.expand(m[6] - c * X - d * N**2) == s.expand(m[7] - j * Y * N) == 0
    assert not s.expand(m[8] - k * X**2 - h * X * N**2).has(X, Y, N)
    assert s.expand(m[9] - Y * N * (u * X + v * N**2)) == 0
    assert 654264 * c == 494312 * L + 392028 and d == 3 * (9 - 2 * L) / 104
    assert (
        9243 * j == 18013 * L + 8895
        and 58740701964399936 * k == 31728791413933900 * L - 84365126284122996
    )
    assert (
        quadratic(229905590613660 * (d * u - v * c))
        == 37659911970400 * L + 108768331780599
    )
    assert (
        quadratic(1146708977363073 * (h * c / (k * d) - 1))
        == 8319749057012276 * L + 3077193056474445
    )
    # Z2.
    r, _, _ = jet(Q(1, 3), Q(1, 2), 0, 5, 2, X, Y, True)
    assert r[3] == 35 * X / 48
    H = 2 * E + Q(1, 8)
    assert s.expand(640 * r[4] + 3 * (439 * X**2 + 8 * H - 83)) == 0
    assert s.expand(2880 * r[5] + 7 * X * (3604 * X**2 + 133 * H - 788)) == 0
    a0 = s.solve(r[4], E)[0]
    cond = s.cancel(((r[5] + 7 * H * r[3] / 16) / X).subs(E, a0))
    assert set(s.solve(cond, X**2)) == {Q(4927, 22451)}
    assert Q(4927, 22451) > Q(1, 15)
    # Z line-shape bound.
    x, A, mass = s.symbols("x A m")
    B = (A * x**3 * (x**2 + 3 * x + 3) + mass * (x**3 - 1) * (x + 1) ** 2) / (
        3 * x * x + 3 * x + 1
    )
    mu = mass + A - B * (1 / x**2 - 1 / (x + 1) ** 2)
    lam = A + mass + (mass + B) / x**3 + (A + B) / (1 + x) ** 3 - mu
    zeta = A * (x - 1) ** 2 * (2 * x**2 + 5 * x + 2) / (x + 1) ** 2 + mass * (
        x**2 + 4 * x + 2
    ) * (2 * x**3 + x**2 + 2 * x + 2) / (x**2 * (x + 1))
    assert s.cancel((3 * x**2 + 3 * x + 1) * (8 * mu - lam) / 2 - zeta) == 0
    print("Z mass recovery coefficients and line spectrum passed")
    return f, g, p, t, m, r


def cartesian(q, x, y, rho, axis, mu, energy, n, mixed=None):
    """Newton coefficients in sigma=(3 sqrt(2 kappa) t /2)^(2/3).

    Use three oriented edge vectors in C summing to zero.  At resonance
    with the energy direction use conservation of energy for the extra row.
    Nothing in this integration uses the projected shape or M equations.
    """
    re = mp.re

    def close(val):
        assert abs(val) < mp.mpf("1e-65"), val

    c = mp.mpc(x, y)
    xi = 2 * mp.mpc((1 - q) * x, q * y) / (2 * q - 1)
    l = 1 / mp.sqrt(1 + abs(c) ** 2)
    d = l * c
    start = [mp.exp(1j * (mp.arg(xi) / 6 + 4 * mp.pi * i / 3)) for i in range(3)]
    w = [(1 + 2 * re(d.conjugate() * v**2)) / 3 for v in start]
    assert min(w) > 0
    mass = [(1 / v) / sum(1 / u for u in w) for v in w]

    def mode(theta):
        beta = theta / (2 * l)
        alpha = -beta * d.conjugate()
        return [alpha * v + beta * v.conjugate() for v in start]

    seed = (
        [mode(1 if axis == 0 else 1j)]
        if mixed is None
        else [[mp.mpc(0)] * 3, mode(1), mode(1j * mixed)]
    )
    gaps = [start]

    def prod(a, b, i):
        return sum(a[h] * b[i - h] for h in range(i + 1))

    def power(a, p, i):
        b = [mp.mpf(1)]
        for h in range(1, i + 1):
            b.append(
                sum(((1 + p) * j - h) * a[j] * b[h - j] for j in range(1, h + 1)) / h
            )
        return b

    def records(n):
        squares = [mp.mpf(0)] * (n + 1)
        pot = squares.copy()
        kin = mp.mpf(0)
        force = []
        for k in range(3):
            z = [r[k] for r in gaps]
            zbar = [v.conjugate() for v in z]
            ss = [re(prod(z, zbar, j)) for j in range(n + 1)]
            pn = power(ss, -mp.mpf(1) / 2, n)
            for j in range(n + 1):
                squares[j] += w[k] * ss[j]
                pot[j] += w[k] * pn[j]
            kin += w[k] * sum(
                (1 + j * rho) * (1 + (n - j) * rho) * re(z[j] * zbar[n - j])
                for j in range(n + 1)
            )
            force.append(prod(z, power(ss, -mp.mpf(3) / 2, n), n))
        acc = [
            mass[i - 1] * force[(i + 1) % 3] - mass[(i + 1) % 3] * force[i - 1]
            for i in range(3)
        ]
        res = []
        for i in range(3):
            val = (
                (1 + n * rho) * (2 * n * rho - 1) * gaps[n][i]
                - acc[(i + 1) % 3]
                + acc[i - 1]
            )
            res.extend((mp.re(val), mp.im(val)))
        res.append(kin - pot[n] - (energy if mu == n else 0))
        close(sum(gaps[n]))
        return mp.matrix(res), squares, pot

    def set_last(a):
        u = mp.mpc(a[0], a[1])
        v = mp.mpc(a[2], a[3])
        gaps[-1] = [u, v, -u - v]

    for i in range(1, n + 1):
        if i <= len(seed):
            gaps.append(seed[i - 1])
        else:
            gaps.append([0, 0, 0])
            const = records(i)[0]
            mat = mp.matrix(7, 4)
            for j in range(4):
                set_last([int(h == j) for h in range(4)])
                mat[:, j] = records(i)[0] - const
            sol, resid = mp.qr_solve(mat, -const)
            close(resid)
            set_last(sol)
        err, squares, pot = records(i)
        close(mp.norm(err))
    if 0 < mu <= n:
        pot[mu] += 2 * energy
    root = power(squares, mp.mpf(1) / 2, n)
    J = [prod(root, pot, i) for i in range(n + 1)]
    J[0] -= 1
    # Convert from sigma^rho to r^rho by triangular series substitution.
    ans = []
    for i in range(n + 1):
        ans.append(J[i])
        row = power(squares, i * rho / 2, n - i)
        for j, v in enumerate(row):
            J[i + j] -= v * ans[i]
    return ans


def euler_exact():
    """Check the skew formula as an identity of integer polynomials."""
    x, t, u = s.symbols("x t u")
    f = x**4 + 2 * x**3 + x**2 + 2 * x + 1
    g = 2 * x**2 + 3 * x + 2
    a = 2 * (x + 1) ** 2 * g - t * f
    b = t * (x + 1) * f - 2 * g
    d = t * (x + 1) * f - 2 * x**3 * g
    assert (
        s.expand(
            (x + 1) * f - 2 * g - (x - 1) * (x**4 + 4 * x**3 + 7 * x**2 + 6 * x + 3)
        )
        == 0
    )
    B = x**2 * b / d
    m = x**2 * a / ((x + 1) * d)
    assert (
        s.cancel(
            B * (1 + 3 * x + 3 * x * x)
            - x**3 * (x * x + 3 * x + 3)
            - m * (x**3 - 1) * (x + 1) ** 2
        )
        == 0
    )
    mu = 1 + m - B * (1 / x**2 - 1 / (1 + x) ** 2)
    assert (
        s.cancel((1 + t) * mu - (1 + m + (m + B) / x**3 + (1 + B) / (1 + x) ** 3)) == 0
    )
    P = t * (u**3 + 11 * u**2 + 37 * u + 35) + 5 * u**3 + 55 * u**2 + 205 * u + 259
    Q = 4 * u**2 + 30 * u + 56 - t * (u**2 + 6 * u + 7)
    R = (
        t**2 * (u**5 + 16 * u**4 + 98 * u**3 + 284 * u**2 + 385 * u + 196)
        - t * (4 * u**5 + 58 * u**4 + 318 * u**3 + 810 * u**2 + 938 * u + 392)
        + 16 * u**2
        + 112 * u
        + 196
    )
    H = s.cancel(
        ((P + 2 * u * P.diff(u)) * Q * R - u * P * (Q * R).diff(u))
        / (4 * (t - 1) ** 2 * (u * u + 6 * u + 7))
    )
    assert s.degree(H, t) == 2
    assert (
        s.expand(
            H.subs(t, 0)
            - 4 * (2 * u + 7) ** 2 * (15 * u**3 + 150 * u**2 + 490 * u + 518)
        )
        == 0
    )
    assert (
        s.expand(
            H.subs(t, 8)
            - 4 * u**2 * (12 * u**4 + 186 * u**3 + 1078 * u**2 + 2779 * u + 2702)
        )
        == 0
    )
    assert s.expand(H).coeff(t, 2) == -(
        3 * u**6 + 57 * u**5 + 437 * u**4 + 1722 * u**3 + 3661 * u**2 + 3969 * u + 1715
    )
    ux = (x - 1) ** 2 / x
    assert (
        s.cancel(x**2 * Q.subs(u, ux) - a)
        == s.cancel(x**5 * R.subs(u, ux) - b * d)
        == 0
    )

    def poly(val):
        return s.Poly(val, x, t)

    pu = poly(s.cancel(x**3 * P.subs(u, ux)))
    a, b, d = map(poly, (a, b, d))
    w0, w1, w2 = a * d, x * a * b, b * d
    den = w0 + w1 + w2
    h1, h2, h3 = [w0 * poly((x + 1) ** i) + w2 for i in (1, 2, 3)]
    var = h2 * den - h1**2
    skew = h3 * den**2 - 3 * h1 * h2 * den + 2 * h1**3
    assert skew**2 * a * b * d == poly((x - 1) ** 2) * pu**2 * var**3
    print("Z angular skew identity and strict derivative passed")


def sharp(f):
    b = (s.sqrt(2977) - 13) / 52
    sq = (3572035872600 * L + 39951847375080) / (222878886049625 * L + 1316844885818514)
    assert s.cancel(f[5].subs(X**2, sq)) == 0
    assert Q(28, 1000) < sq.subs(L, b) < Q(29, 1000)
    q = Q(4, 13)
    assert (2 * q - 1) ** 2 > (3 - 4 * q) * Q(29, 1000)
    assert 26 * b**2 + 13 * b - 27 == 0 or s.simplify(26 * b**2 + 13 * b - 27) == 0
    print(
        "Z optimal exponents in time",
        s.N((4 + 14 * b) / 3, 12),
        s.N((4 + 3 * (s.sqrt(137) - 1) / 2) / 3, 12),
    )


def test():
    f, g, p, t, m, r = exact()
    sharp(f)
    euler_exact()
    count = 0
    largest = 0
    with mp.workdps(90):

        def number(value):
            return mp.mpf(str(value.evalf(90)))

        def check(q0, axis, x0, y0, mu, energy, vec, mixed=None):
            nonlocal count, largest
            rho0 = (s.sqrt(1 + 24 * (1 - q0 if axis else q0)) - 1) / 4
            if mixed is not None:
                rho0 = (s.sqrt(337) - 5) / 52
            q, x, y, rho = map(number, (q0, x0, y0, rho0))
            got = cartesian(
                q,
                x,
                y,
                rho,
                axis,
                mu,
                number(energy),
                len(vec) - 1,
                None if mixed is None else number(mixed),
            )
            for i, v in enumerate(vec):
                target = number(
                    v.subs(
                        {
                            X: x0,
                            Y: y0,
                            L: rho0,
                            E: energy,
                            N: Q(0) if mixed is None else mixed,
                        }
                    )
                )
                err = abs(got[i] - target)
                largest = max(largest, err)
                assert err < mp.mpf("1e-65"), (q, i, err)
                count += 1

        for x in [Q(0), Q(7, 50), Q(17, 100), -Q(1, 4)]:
            q = Q(4, 13)
            y = s.sqrt(((2 * q - 1) ** 2 - (3 - 4 * q) * x * x) / (4 * q - 1))
            check(q, 1, x, y, 0, Q(0), f)
        for y in [Q(0), Q(1, 3), -Q(3, 5)]:
            q = Q(5, 27)
            x = s.sqrt(((2 * q - 1) ** 2 - (4 * q - 1) * y * y) / (3 - 4 * q))
            check(q, 0, x, y, 3, Q(4, 7) - y, g)
        for energy in [Q(-1, 4), Q(0), Q(13, 19)]:
            check(Q(1, 3), 0, Q(0), s.sqrt(Q(1, 3)), 2, energy, p)
        for y in [Q(0), Q(-4, 5)]:
            check(Q(1, 4), 0, s.sqrt(Q(1, 8)), y, 0, Q(0), t)
        for x in [Q(1, 7), Q(-1, 4)]:
            q = Q(1, 3)
            y = s.sqrt(((2 * q - 1) ** 2 - (3 - 4 * q) * x * x) / (4 * q - 1))
            check(q, 0, x, y, 2, Q(4, 5) - x, r)
        q = (4 + 2 * (s.sqrt(337) - 5) / 52) / 13
        for x, am in [
            (Q(1, 7), Q(-2, 5)),
            (Q(-1, 8), Q(3, 2)),
            (Q(0), Q(1)),
            ((1 - 2 * q) / s.sqrt(3 - 4 * q), Q(-1)),
        ]:
            y = s.sqrt(
                s.simplify(((2 * q - 1) ** 2 - (3 - 4 * q) * x * x) / (4 * q - 1))
            )
            check(q, 0, x, y, 0, Q(0), m, am)
    print(
        "Y and Z Newton series checks",
        count,
        "largest absolute discrepancy",
        mp.nstr(largest, 5),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O so the checks run.")
    test()

"""Exploratory cubic and quartic test at absolute shear one half."""

from flint import fmpq_mpoly_ctx, fmpq as Q
from itertools import permutations

base = "a,p,w,l,n,k,s23,s29,s31,s37,s41,s43,s47,s53,s59,s61,s67,s71,s73,s79,s83,s89,s97,s101,s103,s107,s109,s113,s127,s131,s137,s139,s149,s151,s157,s163,s167,s173,s179,s181,s191,s193,s197,s199,s211,s223,s227,r,d".split(
    ","
)
C = fmpq_mpoly_ctx.get(base)
(
    a,
    p,
    w,
    l,
    n,
    k,
    s23,
    s29,
    s31,
    s37,
    s41,
    s43,
    s47,
    s53,
    s59,
    s61,
    s67,
    s71,
    s73,
    s79,
    s83,
    s89,
    s97,
    s101,
    s103,
    s107,
    s109,
    s113,
    s127,
    s131,
    s137,
    s139,
    s149,
    s151,
    s157,
    s163,
    s167,
    s173,
    s179,
    s181,
    s191,
    s193,
    s197,
    s199,
    s211,
    s223,
    s227,
    r,
    d,
) = C.gens()
o = a * 0
one = o + 1


def force(b, c):
    return {
        1: (l, o, o),
        2: (-s43, n, o),
        4: (-s23, -s29, one),
        8: (-s53, -s59, -s37),
        16: (-s61, -s67, -s41),
        32: (-s71, -s73, -s47),
        64: (-s79, -s83, -s127),
        3: (-s89, -s97, k),
        6: (-s101, -s103, -s31),
        12: (-s107, -s109, -s113),
        24: (-s131, -s137, -s139),
        48: (-s149, -s151, -s157),
        9: (-s163, -s167, -s173),
        18: (-s179, -s181, -s191),
        36: (-s193, -s197, -s199),
        27: (-s211, -s223, -s227),
    }[2**b * 3**c]


def unpack(poly):
    ans = [o] * 3
    for powers, coeff in poly.to_dict().items():
        b, c = map(int, powers[-2:])
        key = b, c
        vector = force(b, c)
        v = C.from_dict({powers[:-2] + (0, 0): coeff})
        for z, u in enumerate(vector):
            ans[z] -= v * u
    return ans


def combine(x):
    return x[0] + r * x[1] + d * x[2]


def series(beta, cw=1):
    cols = lambda x, y, z: [
        [one * x[0], one * x[1], one * x[2]],
        [one * y[0], one * y[1], one * y[2]],
        [one * z[0], one * z[1], one * z[2]],
    ]
    q = [
        cols([1, 0, 0], [0, 0, 0], [0, 0, 0]),
        cols([0, beta, 0], [p, 1, 0], [1, 0, 0]),
    ]
    f = [one]
    rad = [one]
    for m in range(1, 8):
        u = [[combine(y) for y in C0] for C0 in q]
        if m < 7:
            rad.append(
                sum(
                    (1, cw, w)[j] * u[a0][j] * u[m - a0][j]
                    for a0 in range(m + 1)
                    for j in range(3)
                )
            )
            f.append(
                -sum((2 * m + a0) * rad[a0] * f[m - a0] for a0 in range(1, m + 1))
                / (2 * m)
            )
        v = []
        for j0 in range(3):
            if m == 7 and j0 < 2:
                v.append([o, o, o])
                continue
            force = unpack(
                sum(f[m - a0] * u[a0][j0] for a0 in range(int(j0 == 2), m + 1))
            )
            v.append(
                [
                    a * (y + l * (1 - m * (m - 1) // 2) * b) / (m * (m + 1))
                    for y, b in zip(force, q[m][j0])
                ]
            )
        q.append(v)
    V = {}
    for m in range(4, 10):
        V[m] = sum(
            (1 if (j - i) % 3 == 1 else -1)
            * q[ii][0][i]
            * q[jj][1][j]
            * q[m - ii - jj][2][z]
            for i, j, z in permutations(range(3))
            for ii in range(m - 1)
            for jj in range(1, m - ii)
        )

    return V


def sub(poly, v, value):
    return poly.compose(*[value if vv == v else vv for vv in C.gens()])


def eliminated():
    V = series(1, 4)
    pp = -(V[6] / (2 * a) - p)
    ww = sub(V[7] / a * 8 + w, p, pp)
    return pp, ww, *[sub(sub(V[jj] / a, p, pp), w, ww) for jj in (8, 9)]

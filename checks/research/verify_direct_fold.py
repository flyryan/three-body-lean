"""Exact checks of the energy curvature identities, cone tests and two folds."""

import sys
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
from random import Random

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import direct_fold as df
from src.direct_collapse import at_duration, dilation
from src.validated_three_body import UnverifiedStep

Q = ((0, 0, 0), (1, 0, 0), (F(13, 20), F(9, 20), F(3, 5)))
M = (8, 9, 10)
G = F(1, 27)


def identities():
    # Scalar derivatives of a squared length, energy, and the Gram kinetic
    # dual. Test noncommuting, nonsimultaneously diagonalizable matrices.
    t, b, u = sp.symbols("t b u")
    a = sp.Function("a")(u)
    assert sp.diff(2 * u * a.diff(u) - a, u, 2).expand() == 3 * a.diff(
        u, 2
    ) + 2 * u * a.diff(u, 3)
    assert [
        sp.diff(1 / sp.sqrt(1 + 2 * t * b), t, i).subs(t, 0) for i in (1, 2, 3)
    ] == [-b, 3 * b * b, -15 * b**3]
    rng = Random(717)
    for _ in range(24):

        def sym():
            x, y, z = (rng.randint(-5, 5) for _ in range(3))
            return sp.Matrix([[x, y], [y, z]])

        H = sym() ** 2 + sp.eye(2)
        R, S, P = sym(), sym(), sym()
        A = H + t * R
        B = S + t * P
        L = H * S + S * H + t * (H * P + P * H + R * S + S * R)
        residual = L - A * B - B * A
        assert residual.expand() == -t * t * (R * P + P * R)
        K = (sp.trace(L * B - A * B**2) / 2).expand()
        assert 2 * K.coeff(t, 2) == sp.trace(H * P**2)
        assert 6 * K.coeff(t, 3) == -3 * sp.trace(R * P**2)
    assert (
        sp.expand(
            -3 * b + 6 * (b - 3 * b**2) + 30 * b**3 - 3 * b * (1 - 6 * b + 10 * b**2)
        )
        == 0
    )
    assert (
        sp.expand(
            1
            - 6 * b
            + 10 * b**2
            - sp.Rational(1, 10)
            - 10 * (b - sp.Rational(3, 10)) ** 2
        )
        == 0
    )
    # determinant of the unweighted physical projector Gram
    for _ in range(40):
        p = sp.Matrix(
            [sp.Rational(rng.randint(-20, 20), 7), sp.Rational(rng.randint(1, 14), 5)]
        )
        q = sp.Matrix([1, 0])
        vectors = [p, q, q - p]
        l = [v.dot(v) for v in vectors]
        B = sp.Matrix(
            [
                [v.dot(w) ** 2 / (l[i] * l[j]) for j, w in enumerate(vectors)]
                for i, v in enumerate(vectors)
            ]
        )
        assert B.det() == 2 * (p[1] ** 2) ** 3 / sp.prod(l) ** 2
        # Test the exact geometric input test under every relabeling.
        v = ((0, 0, 0), (1, 0, 0), (F(p[0]), F(p[1]), 0))
        tests = [
            df.domain(tuple(v[i] for i in perm), tuple(M[i] for i in perm), G)
            for perm in permutations(range(3))
        ]
        assert len({(d.radius, d.determinant, d.covered) for d in tests}) == 1
    r = sp.symbols("r", positive=True)
    # The sufficient meridian condition includes all tip heights at least
    # the equilateral one up through apex ratio 32.
    assert df.meridian(32, F(1, 10**25), F(1, 4))
    assert not df.meridian(33, F(1, 10**25), F(1, 4))
    assert (
        sp.simplify(
            sp.diff(r / (1 - r) + 1 / (4 * u * r ** sp.Rational(3, 2) * (1 - r)), r)
            - (8 * u * r ** sp.Rational(5, 2) + 5 * r - 3)
            / (8 * u * r ** sp.Rational(5, 2) * (1 - r) ** 2)
        )
        == 0
    )
    print(
        "Energy, 24 kinetic directions, 40 projector determinants, 240 labeling checks passed.",
        flush=True,
    )


def reject(fun):
    try:
        fun()
    except (ValueError, UnverifiedStep):
        return
    raise AssertionError("Inconsistent data accepted")


def point_inside(a, b):
    assert len(a) == len(b) == 3
    for p, q in zip(a, b, strict=True):
        for x, y in zip(p, q, strict=True):
            assert x.lower <= y.lower <= y.upper <= x.upper


def general_slope():
    # A very thin shape and a completely different mass ordering. The
    # point-to-window bound is valid even if the fold tests are inconclusive.
    for q, m in (
        (Q, (1, 11, 3)),
        (((0, 0, 0), (1, 0, 0), (F(5, 12), F(1, 30), 0)), (1, 1, 1)),
    ):
        d = df.domain(q, m, 1)
        assert not d.covered
        reject(lambda d=d: df.search(d))
        a = at_duration(q, m, 1, 1)
        b = at_duration(q, m, 1, 1 + F(1, 10**8))
        v = df.widen(a, b.start)
        point_inside(v.velocities(q), b.velocities(q))
        for p, r in zip(v.scaled, b.scaled, strict=True):
            assert p.interior_contains(r)
        reject(lambda a=a: df.widen(a, F(1, 2)))
    print(
        "Global slope checked against independent right-end proofs outside both domains.",
        flush=True,
    )


def example(q, m, G, e0, e1, low, high, time, short, long, iso=False):
    d = df.domain(q, m, G)
    assert d.covered and d.symmetric == iso
    if iso:
        assert (2 - d.radius**2) * d.determinant < 1
    else:
        assert d.determinant > F(".591") and d.radius < F(".267")
        assert d.strong(1) > F(".04")
    f = df.search(d)
    assert F(low) < f.energy.lower < f.energy.upper < F(high)
    assert f.energy.width < F(6, 10**18)
    assert abs(f.middle - F(time)) < F(1, 10**10)
    assert f.middle == F("0.7402393916875" if iso else "1.0058523280625")
    assert f.launch.stop - f.launch.start == F(2, 10**9)
    assert f.count(f.energy.lower) is None and f.count(f.energy.upper) is None
    assert f.count(0) == f.count(1) == 1 and f.count(F(low)) == 0
    assert f.count(F(high)) == 2
    if not iso:
        assert f.count(F("-9.60")) == 0
    assert (
        f.launch.energy().lower
        <= f.energy.lower
        <= f.energy.upper
        <= f.launch.energy().upper
    )
    c = f.refined
    assert c.energy().lower <= f.energy.lower <= f.energy.upper <= c.energy().upper
    assert dilation(c).lower > 0
    point_inside(f.launch.velocities(q), c.velocities(q))
    print(
        "Fold",
        m,
        "time",
        float(f.middle),
        "energy*1e24",
        int(f.energy.lower * 10**24),
        int(f.energy.upper * 10**24),
        "dilation",
        float(dilation(c).lower),
        float(dilation(c).upper),
        flush=True,
    )
    for n, target in enumerate((F(e0), F(e1))):
        assert f.count(target) == 2
        u, v = df.pair(f, target, width=F(1, 10**12))
        assert (
            u.short
            and not v.short
            and u.clock.stop < f.launch.start < f.launch.stop < v.clock.start
        )
        l, r = (w.clock for w in (u, v))
        assert l.energy().contains(target) and r.energy().contains(target)
        assert dilation(l).lower > 0
        if not n:
            assert dilation(r).lower > 0
            if not iso:
                assert l.velocities(q)[0][0].lower - r.velocities(q)[0][0].upper > F(
                    391, 10**9
                )
        else:
            assert dilation(r).upper < 0
            short, long = (
                ("0.677452209766", "0.814739360563")
                if iso
                else ("0.978886015310", "1.034226578181")
            )
        for box, t in ((l, short), (r, long)):
            assert F(t) - F(2, 10**12) < box.start < box.stop < F(t) + F(2, 10**12)
        assert l.velocities(q)[0][0].lower > r.velocities(q)[0][0].upper
        for w in (u, v):
            val = w.clock.velocities(q)
            point_inside(val, w.endpoint.velocities(q))
            assert w.clock.stop - w.clock.start == F(2, 10**12)
            assert max(z.width for row in val for z in row) < (
                F(2, 10**9) if iso else F(5, 10**10)
            )
        print(
            "Pair",
            float(target),
            "times",
            float(l.start),
            float(r.start),
            "first vx difference >",
            float(l.velocities(q)[0][0].lower - r.velocities(q)[0][0].upper),
            flush=True,
        )
    reject(lambda: df.pair(f, F(low)))
    reject(lambda: df.pair(f, f.energy.lower))
    reject(lambda: df.check_fold(d, (l.anchor, l.anchor, r.anchor), f.launch))
    return f


def main():
    identities()
    general_slope()
    example(
        Q,
        M,
        G,
        "-9.579469011004",
        "-9.575",
        "-9.579469011004478425",
        "-9.579469011004478418",
        "1.0058523281",
        "1.005852041955",
        "1.005852614187",
    )
    example(
        ((0, 0, 0), (1, 0, 0), (F(1, 2), F(3, 8), 0)),
        (1, 1, 1),
        F(1, 3),
        "-1.316935585733",
        "-1.31",
        "-1.316935585733430508",
        "-1.316935585733430505",
        "0.7402393917",
        "0.740238854661",
        "0.740239928718",
        True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()

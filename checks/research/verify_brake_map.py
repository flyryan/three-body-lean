"""Check a transverse focus, approach from both sides, and independent flows.

The root in the exactly flat case is a first zero of the transverse
matrix, not a physical crossing. For equal masses and equal gaps we also
enclose it independently by an alternating scalar series.
"""

import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import brake_map as bm
from src import global_flow as gf
from src import global_taylor as gt
from src.validated_three_body import Interval as I
from src.validated_three_body import UnverifiedStep


def overlap(a, b):
    return max(a.lower, b.lower) <= min(a.upper, b.upper)


def inverse_tangent(z):
    assert 0 <= z.lower and z.upper <= F(1, 4)
    t = z
    x = t
    for k in range(1, 36):
        t = -t * z * z
        x += t / (2 * k + 1)
    return x + I.bounds(0, max(t.upper, -t.lower) * z.upper * z.upper / 73, z.bits)


def euler_control():
    # Equal outer masses at 0,1 with the third midway. Use s=tan(eta).
    # Relative size r=1/(1+s^2). The transverse displacement divided by r
    # satisfies (1+s^2)y''+(14/5)y=0.
    bits = 192
    result = bm.first_contact(
        (1, F(1, 2), F(1, 4)), (1, 1, 1), width=F(1, 256), bits=bits, order=44
    )
    assert result.boundary and result.determinant_slope.hi < 0
    r = result.gram[0].sqrt()
    w = r.reciprocal() - 1
    assert 0 < w.lower < w.upper < F(99, 100)

    def sine_test(point):
        z = I.point(point, bits)
        t = y = I.point(1, bits)
        # Alternating, decreasing from the second term. Two consecutive
        # partial sums enclose the exact result.
        for n in range(0, 8000, 2):
            t = -t * z * (5 * n * (n - 1) + 14) / (5 * (n + 1) * (n + 2))
            old = y
            y += t
        return I(min(old.lo, y.lo), max(old.hi, y.hi), bits)

    assert sine_test(w.lower).lo > 0 > sine_test(w.upper).hi
    # No earlier zero. If there were two, the Dirichlet Poincare inequality
    # between them would require pi^2 <= (14/5) times their squared gap.
    s = w.sqrt()
    quarter_pi = 4 * inverse_tangent(I.point(F(1, 5), bits)) - inverse_tangent(
        I.point(F(1, 239), bits)
    )
    arc = quarter_pi - inverse_tangent((1 - s) * (1 + s).reciprocal())
    t = (arc + s * r) * I.point(F(1, 20), bits).sqrt()
    assert overlap(t, result.time) and t.width < F(1, 10**18)
    assert result.time.lower > F("0.2861312011630112") and result.time.upper < F(
        "0.2861312011630114"
    )
    print(
        "Symmetric Euler focus:",
        float(t.lower),
        "relative size",
        float(r.lower),
        "alternating scalar and matrix brackets agree.",
        flush=True,
    )


def replay(s, h, m, result):
    # No F matrix or determinant equation in this integration.
    data = gf.prepare(((0, 0, 0), (1, 0, 0), (s, h, 0)), ((0, 0, 0),) * 3, m, bits=208)
    steps = gt.integrate(data, F(1, 8), 84, 48, pieces=2, guard_bits=16)
    for dt, sign in ((-F(1, 10**15), 1), (F(1, 10**15), -1)):
        t = (result.time.lower + result.time.upper) / 2 + dt
        x = data.positions(gt.at_time(steps, t, rounds=108))
        p, q = gf.diff(x[1], x[0]), gf.diff(x[2], x[0])
        det = (p[0] * q[1] - p[1] * q[0]) / h
        assert (sign * det).lo > 0
    print(
        "Independent spatial integration confirmed area crossing, height", h, flush=True
    )


def check_asymmetric():
    m = (3, 4, 5)
    s = F(2, 5)
    results = {}
    for h in (F(0), F(1, 10), F(1, 10**3), F(1, 10**6), F(1, 10**9)):
        contact = bm.first_contact(
            (1, s, s * s + h * h), m, width=F(1, 256), order=54, bits=260, rounds=87
        )
        assert contact.boundary == (h == 0) and contact.determinant_slope.hi < 0
        time, gram = contact.rescale(80)
        x, y, z = gram
        assert (x * z - y * y).contains(0) and y.lo > 0 and z.upper < x.lower
        assert time.width < F(1, 10**20)
        results[h] = time, gram
        print(
            "Release potential 80, tip height/base",
            h,
            "time",
            float(time.lower),
            "width",
            float(time.width),
            "endpoint ratio",
            float((y * x.reciprocal()).lower),
            "certified cells",
            contact.steps,
            flush=True,
        )
        if h:
            time0, gram0 = results[F(0)]
            ratio = (time - time0) / (h * h)
            assert F(13, 100) < ratio.lower < ratio.upper < F(3, 20)
            assert all(
                (a - b).upper < 4 * h * h and (a - b).lower > -4 * h * h
                for a, b in zip(gram, gram0)
            )
            if h in (F(1, 10), F(1, 10**6)):
                for side in (h, -h):
                    replay(s, side, m, contact)
    # Independent time and length scaling in a reversed pair labelling.
    x, y, z = (F(1), s, s * s)
    other = bm.first_contact(
        (4 * x, 4 * (x - y), 4 * (x + z - 2 * y)),
        (4, 3, 5),
        width=F(1, 128),
        bits=230,
        order=46,
    )
    tt, (a, b, c) = other.rescale(80)
    time, (x, y, z) = results[F(0)]
    assert overlap(time, tt) and all(
        overlap(i, j) for i, j in zip((x, x - y, x + z - 2 * y), (a, b, c))
    )
    q = F(8, 13)
    close = bm.first_contact(
        (1, q, q * q), (1, 2, 4), bits=300, order=64, width=F(1, 256), pieces=3
    )
    assert close.boundary and close.time.width < F(1, 10**22)
    r, s, t = close.gram
    assert (r + t - 2 * s).upper < F(1, 200) ** 2
    print(
        "Ordinary near-binary focus:",
        float(close.time.lower),
        "gap",
        float((r + t - 2 * s).sqrt().upper),
        flush=True,
    )
    for bad in ((1, 1, 1), (1, 3, 1)):
        try:
            bm.first_contact(bad, m)
        except ValueError:
            pass
        else:
            raise AssertionError("Bad flat or nonphysical input accepted")
    for gram in ((1, F(1, 2), 1), (1, F(1, 2), F(1, 4))):
        try:
            bm.first_contact(gram, m, max_steps=1, width=F(1, 500))
        except UnverifiedStep:
            pass
        else:
            raise AssertionError("No crossing expected")
    print("Scale, relabelling, undersized budget and singular controls passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O or -OO. The checks use Python assertions.")
    euler_control()
    check_asymmetric()

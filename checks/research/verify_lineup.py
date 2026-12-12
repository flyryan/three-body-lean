"""Check the numerical bounds used in the two proposed lineup constructions."""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import lineup as lu
from src.validated_three_body import PAIRS, UnverifiedStep
from src.validated_three_body import Interval as I

DATA = Path(__file__).with_name("lineup_centers.json")


def from_newton(s, G, q, velocity):
    """Differentiate observed shape twice using the original three forces."""
    m = s.data.masses

    def pt(x):
        return I.point(x, s.bits)

    def sub(x, y):
        return tuple(a - b for a, b in zip(x, y, strict=True))

    def scale(a, x):
        return tuple(a * b for b in x)

    def cross(x, y):
        return x[0] * y[1] - x[1] * y[0]

    dot = lu.dot

    def jac(X):
        gap = sub(X[1], X[0])
        offset = tuple(z - (a * m[0] + b * m[1]) / (m[0] + m[1]) for a, b, z in zip(*X))
        return scale(pt(m[0] * m[1] / (m[0] + m[1])).sqrt(), gap) + scale(
            pt(m[2] * (m[0] + m[1]) / sum(m)).sqrt(), offset
        )

    root = pt(sum(m) / sum(m[i] * m[j] for i, j in PAIRS)).sqrt()

    def distance(i, j):
        z = sub(q[i], q[j])
        return dot(z, z).sqrt()

    inv = [distance(i, j).reciprocal() for i, j in PAIRS]
    A = []
    for i in range(3):
        f = [pt(0), pt(0)]
        for j in range(3):
            if i == j:
                continue
            d = distance(i, j).reciprocal()
            for k in range(2):
                f[k] += G * m[j] * (q[j][k] - q[i][k]) * d * d * d
        A.append(f)
    X, P, B = map(jac, (q, velocity, A))
    U = sum(G * m[i] * m[j] * u for (i, j), u in zip(PAIRS, inv, strict=True))
    f = ((2 * U - 1) * dot(P, P).reciprocal()).sqrt()
    P = scale(f, P)
    J = cross(X[:2], P[:2]) + cross(X[2:], P[2:])
    I0 = dot(X, X)
    I1 = 2 * dot(X, P)
    I2 = 2 * (dot(X, B) + dot(P, P))
    R = I0.sqrt()
    a = R.sqrt()
    b = J * a.reciprocal()
    v = I1 * a.reciprocal() / 2

    def shape(x, y):
        return (
            dot(x[:2], y[:2]) - dot(x[2:], y[2:]),
            dot(x[:2], y[2:]) + dot(x[2:], y[:2]),
            cross(x[:2], y[2:]) + cross(y[:2], x[2:]),
        )

    n = scale(I0.reciprocal(), shape(X, X))
    n1 = scale(I0.reciprocal(), sub(scale(2, shape(X, P)), scale(I1, n)))
    L = tuple(2 * (a0 + a1) for a0, a1 in zip(shape(P, P), shape(X, B), strict=True))
    n2 = scale(I0.reciprocal(), sub(sub(L, scale(2 * I1, n1)), scale(I2, n)))
    speed = scale(R * a, n1)
    accel = tuple(
        R * R * R * x + v * y * F(3, 2) for x, y in zip(n2, speed, strict=True)
    )
    D = scale(root * R, inv)
    dd = tuple(
        x
        * (v - R * a * d * d * f * dot(sub(q[i], q[j]), sub(velocity[i], velocity[j])))
        for (i, j), x, d in zip(PAIRS, D, inv, strict=True)
    )
    v1 = R * I2 / 2 - v * v / 2
    ys = (*n, *speed, v, a, b, *D, pt(0))
    dy = (*speed, *accel, v1, a * v / 2, -b * v / 2, *dd, a * a * a)
    assert (dot(P, P) / 2 - U).contains(-F(1, 2))

    def agree(x, y):
        z = x - y
        return z.contains(0) and z.width < F(1, 10**50)

    def right(y):
        return all(agree(u, w) for u, w in zip(dy, s.rhs(y), strict=True))

    assert right(ys)
    assert all(
        agree(x, (1 + lu.dot(beta, sub(n[:2], s.data.pole[:2]))).sqrt().reciprocal())
        for x, beta in zip(D, s.data.beta, strict=True)
    )
    assert not right((*ys[:8], -b, *ys[9:]))
    shift = (D[1], D[2], D[0])
    assert not right((*ys[:9], *shift, ys[12]))


def controls():
    rng = Random(21871)
    for which in ("equal", "unequal"):
        s, G, _ = lu.example(which)
        for i in range(40):

            def p(t, bits=s.bits):
                return I.point(F(t, 32), bits)

            def r():
                return p(rng.randrange(-4, 5))

            q = (
                (r(), r()),
                (p(15) + r(), r()),
                (p(6) + r(), (-1) ** i * (p(12) + r())),
            )
            P = tuple((r(), r()) for _ in range(3))
            from_newton(s, G, q, P)
    print("80 inertial checks, 80 reversed gyroscopes and 80 gap swaps rejected")


def table(which, refined, raw):
    bits, order, step, parts = (
        (384, 46, F(1, 10), 3) if refined else (320, 48, F(1, 8), 2)
    )
    # Each entry is the corresponding row in the table in draft AW.
    max_steps, max_sigma, min_ratio = {
        ("equal", 320): (645, F("0.046"), F("0.704")),
        ("equal", 384): (806, F("0.042"), F("0.705")),
        ("unequal", 320): (733, F("0.0106"), F("0.692")),
        ("unequal", 384): (917, F("0.0097"), F("0.693")),
    }[which, bits]
    s, _, width = lu.example(which, bits)
    H, p = lu.centers(raw[which])
    q = lu.triangle(s)
    d, M, bound = lu.placement_checks(s, H, p, width, q)
    print(which, bits, "placement bounds", float(d), float(M), float(bound), flush=True)
    angles = []
    for i in (1, -1):
        for j in (3, 2, 1):
            c = lu.cover(
                s,
                i,
                j,
                H,
                p[i * j],
                width=width,
                bound=4,
                step=step,
                order=order,
                parts=parts,
            )
            A = c.section
            r12 = A[7].square() * A[9].reciprocal()
            sigma = 1 - c.margin
            print(
                i * j,
                c.steps,
                "sigma",
                float(sigma),
                "ratio",
                float(c.gap_ratio),
                "time",
                float(A[-1].lower),
                float(A[-1].upper),
                "r12",
                float(r12.lower),
                float(r12.upper),
                flush=True,
            )
            # Compare the exact bounds, not the rounded numbers printed above.
            assert c.gap_ratio > min_ratio and sigma < max_sigma and c.steps <= max_steps
            assert A[5].upper < -F(65, 100)
            assert A[-1].lower > F("1.755") and A[-1].upper < F("1.757")
            assert c.minimum[6].contains(0)
            assert c.minimum[7].lower >= s.spin and c.minimum[7].upper < s.spin * F(
                "1.001"
            )
            if which == "unequal":
                assert sigma < F(11, 1000)
                assert A[-1].width < F(1, 10**6)
                assert A[7].lower > 1 and A[7].upper < F("1.04")
                assert -F(1, 10**6) < A[6].lower and A[6].upper < F(1, 10**6)
                J = A[7].square().square()
                ref = {1: F("1.13077"), 2: F("1.13408"), 3: F("1.13735")}[j]
                assert max(abs(J.lower - ref), abs(J.upper - ref)) < F("0.00002")
                target = {3: "1.756621", 2: "1.755955", 1: "1.755201"}[j]
                assert max(
                    abs(A[-1].lower - F(target)), abs(A[-1].upper - F(target))
                ) < F(1, 10**6)
                if j == 1:
                    assert r12.upper < F("0.85")
                if j == 3:
                    assert r12.lower > F("1.4")
                if j == 2:
                    assert r12.upper < F("0.85")
            angles.append(A)
    assert len(angles) == 6
    return angles


def synchronizer():
    """All three prescribed readings, both branches, every admissible drift."""
    eps = F(1, 10**6)
    tol = F(5, 1000)
    a = F("1.756")
    # Difference of two times for common prefixes of any length.
    assert 2 * eps * (1 + 1 / (1 - F("0.022"))) + eps < F("0.00001")
    times = [F(t) for t in ("1.755201", "1.755955", "1.756621")]
    for x in times:
        for correction, lo, hi in [
            (times[0], -F("0.00001"), tol),
            (times[2], -tol, F("0.00001")),
        ]:
            delta = 2 * (x + 2 * correction - 3 * a)
            assert -tol < lo + delta - 6 * eps and hi + delta + 6 * eps < tol
        assert tol + abs(x - a) + eps < F("0.006")
    t = F("0.006")
    assert F("0.69") - 4 * t > F("0.4")
    assert F("0.00002") + 3 * eps * t + F(5, 2) * t * t < F("0.00012")
    assert F("1.13077") + F("0.00012") < F("1.131")
    assert F("1.13408") - F("0.00012") > F("1.1339")
    assert F("1.13408") + F("0.00012") < F("1.1343")
    assert F("1.13735") - F("0.00012") > F("1.1372")
    print("Clock drift and inertia bands checked")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--propose",
        action="store_true",
        help="Print fresh unverified rational starting guesses as JSON and exit",
    )
    parser.add_argument("--model", choices=("equal", "unequal", "both"), default="both")
    parser.add_argument(
        "--refine", action="store_true", help="Require success also on the second mesh"
    )
    parser.add_argument(
        "--quick",
        action="store_true",
        help="Only run the equations and negative controls",
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use Python with assertions enabled. Remove -O and -OO.")
    if args.quick and args.refine:
        parser.error("Choose either --quick or --refine.")
    if args.propose:
        print(
            json.dumps(
                {k: lu.propose(k) for k in ("equal", "unequal")}, default=str, indent=2
            )
        )
        return
    controls()
    synchronizer()
    raw = json.loads(DATA.read_text())
    for k in ("equal", "unequal"):
        if args.model not in ("both", k):
            continue
        s, _, width = lu.example(k)
        H, p = lu.centers(raw[k])
        for bad in (
            {1: (H[1][0], H[1][0]), -1: H[-1]},
            {1: H[1], -1: tuple(lu.flip(c) for c in H[1])},
        ):
            try:
                lu.cover(s, 1, 3, bad, p[3], width=width, bound=4)
            except UnverifiedStep as e:
                assert "Singular" in str(e)
            else:
                raise AssertionError("rank loss went unchecked")
        if args.quick:
            continue
        a = table(k, False, raw)
        if args.refine:
            b = table(k, True, raw)
            for x, y in zip(a, b, strict=True):
                assert all(
                    max(u.lower, v.lower) <= min(u.upper, v.upper)
                    for u, v in zip(x, y, strict=True)
                )
    if args.quick:
        print("Control tests passed. No full mesh checks were requested.")
    else:
        print("LINEUP CHECKS PASSED")


if __name__ == "__main__":
    main()

"""Zero angular momentum, equilateral-in to Euler-out, on the collision face."""

import argparse
import sys
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import zero_spin as zs
from src.validated_three_body import UnverifiedStep


def reduce(word):
    r = []
    for x in word:
        if r and r[-1] == x:
            r.pop()
        else:
            r.append(x)
    return tuple(r)


def words():
    """All six choices of the sewing excursion, all small allowed parities."""
    count = 0
    for i, j, k in permutations((1, 2, 3)):
        P = (i, j, k, i)
        R = P[::-1]
        for x, y, z in permutations((1, 2, 3)):
            Q = (x, y, z, x)
            for a, b, c in product(range(4), repeat=3):
                sew = Q + (y,) * (2 * c) + Q[::-1]
                middle = R + (k,) * (2 * a) + P + (j,) * (2 * b + 1)
                assert reduce(sew) == ()
                assert reduce(middle + sew) == (j,)
                count += 1
    print(count, "symbolic block checks")


def check(mesh):
    r = zs.certify(mesh=mesh)
    assert r.count == (657, 987)[mesh]
    assert r.min_gap > (F(".02274"), F(".02277"))[mesh]
    assert min(r.contact_speeds) > F(".001")
    print("Cells", r.count, "minimum gap above", float(r.min_gap), "letters", r.code)
    result = zs.test_tail(r.shooting, zs.stable_test())
    assert r.contraction < F(1, 20)
    assert result[1] > F("7.4e-6") and r.orientation > F("1.51e-5")
    print(
        "Contraction bound, sign margin, derivative margin", *[float(f) for f in result]
    )
    margins = (
        ("5e-8", "1.6e-5", "3e-9"),
        ("2e-15", "5e-13", "3e-9"),
        ("6.2e-5", "5e-16", "3e-13"),
        ("5e-4", "1e-15", "5e-13"),
    )
    for row, allowed in zip(r.shooting, margins, strict=True):
        bounds = tuple(zs.wb.mag(y) for y in row)
        assert all(x < F(y) for x, y in zip(bounds, allowed, strict=True))
        print(
            "Terminal center, linear, error",
            *[float(zs.lu.mid(y)) for y in row[:2]],
            float(bounds[2]),
        )
    assert r.shooting[0][1].upper < -F("1.52e-5")
    # Destroy the crossing by moving its center or reversing the tested orientation.
    u, *rest = r.shooting
    for bad in (
        (u[0] + 1, u[1], u[2]),
        (u[0], -u[1], u[2]),
        (u[0], u[1], u[2] + F(".0001")),
    ):
        try:
            zs.test_tail((bad, *rest), zs.stable_test())
        except UnverifiedStep:
            continue
        raise AssertionError("Invalid connection accepted")
    return r


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--refine", action="store_true", help="Also recompute on the finer mesh"
    )
    cli.add_argument(
        "--propose",
        action="store_true",
        help="Reproduce the untrusted shooting estimate",
    )
    options = cli.parse_args()
    if options.propose:
        assert zs.find() == zs.CENTER
    words()
    g, rows = zs.stable_test()
    assert max(rows) < F(".033") and g[0].lower > F(".27") and g[2].lower > F("1.59")
    assert zs.isosceles_test() > F(".74")
    print(
        "Local row sums",
        *map(float, rows),
        "meridional coefficient above",
        float(zs.isosceles_test()),
    )
    r = check(0)
    if options.refine:
        s = check(1)
        assert r.directions == s.directions and r.code == s.code
        for row, other in zip(r.shooting, s.shooting, strict=True):
            assert sum(
                max(x.upper - y.lower, y.upper - x.lower)
                for x, y in zip(row[:2], other[:2])
            ) < zs.wb.mag(row[2]) + zs.wb.mag(other[2])
    print("Transverse zero-spin connection on the collision manifold passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled. Remove -O and -OO.")
    main()

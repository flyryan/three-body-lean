"""Compare the nonnegative-energy time bounds to the radial fall integral.

Cases use exact fractions for the input and outward-rounded Arb arithmetic
for square roots and the independent elementary expression. Run from the
repository root with python-flint installed.
"""

from fractions import Fraction as F
from itertools import product

from flint import arb, ctx, fmpq


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def ball(q):
    return arb(fmpq(q.numerator, q.denominator))


def fall(e, k, x):
    """Integral from 0 to x of sqrt(u/(2*(e*u+k))) du."""
    if e == 0:
        return 2 * x * x.sqrt() / (3 * (2 * k).sqrt())
    h = k / e
    return ((x * (x + h)).sqrt() - h * (x / h).sqrt().asinh()) / (2 * e).sqrt()


def series(e, k, i):
    x = i.sqrt()
    w = (2 * e * i + 2 * k * x).sqrt()
    s = i / w
    b = 2 * e * i / (w * w)
    exact = fall(e, k, x)
    require(0 <= b < 1 and s > 0 and exact > 0, "invalid clock")
    if e == 0:
        require((2 * s / 3).overlaps(exact), "zero energy formula")
    else:
        require(
            exact > 2 * s / 3 and exact < fall(arb(0), k, x),
            "positive energy improvement",
        )
    power = arb(1)
    subtotal = arb(0)
    cap = s
    for j in range(96):
        subtotal += 2 * s * power / ((2 * j + 1) * (2 * j + 3))
        power *= b
        hi = subtotal + s * power / (2 * j + 3)
        if e == 0:
            require(
                hi.overlaps(exact) and subtotal.overlaps(exact), "zero energy bracket"
            )
        else:
            require(subtotal < exact < hi < cap, "strict time bracket")
        cap = hi
    return exact


def models():
    # Three equal masses at (-a,0,a), outer velocities directed inward.
    # v^2 = 5 G c / (2 a). Energy is exactly zero at c=1.
    lengths = (F(1, 128), F(1), F(5, 3), F(1024))
    gravities = (F(2, 5), F(1), F(29, 31), F(10**5))
    factors = (
        F(1),
        F(1) + F(1, 1024),
        F(6, 5),
        F(8, 5),
        F(2),
        F(30),
        F(2**40),
        F(2**120),
    )
    for a, g, c in product(lengths, gravities, factors):
        speed_sq = 5 * g * c / (2 * a)
        e = ball(speed_sq - 5 * g / (2 * a))
        i = ball(2 * a * a)
        d = ball(2 * a) * ball(speed_sq).sqrt()
        kappa = ball(3 * g)
        k = (d * d - 2 * e * i) / (2 * i.sqrt())
        require(
            k > kappa and k.overlaps(ball(5 * g) * arb(2).sqrt() / 2), "fitted constant"
        )
        early = series(e, k, i)
        late = series(e, kappa, i)
        # Direct equation for the outer body: a'' = -5 G / (4 a^2).
        outer = fall(e / 2, ball(5 * g / 4), ball(a))
        require(early.overlaps(outer) and late > outer, "Euler time")
        require(
            (i / d).overlaps(i / (2 * e * i + 2 * k * i.sqrt()).sqrt()), "initial scale"
        )
        if a == 1 and (g, c) in ((F(2, 5), 1), (1, F(8, 5))):
            print(
                f"G={g}  v^2={speed_sq}  earliest {early.str(26)}  latest {late.str(26)}"
            )
        yield 1


def main():
    ctx.prec = 2200
    n = sum(models())
    print(
        f"PASS {n} symmetric line starts, {2 * n} comparisons with the fall integral, {2 * n * 96} finite brackets"
    )


if __name__ == "__main__":
    main()

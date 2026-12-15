"""Exact checks of the printed examples and the rounding test in docs/Spin.md.

These checks take the saved Lean output as input. The separate harmonic
calculation in probe.py and distance.py cross-checks the enclosures.
"""
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(test, reason):
    if not test:
        raise ValueError(reason)


def rows(name):
    return [line.split() for line in (HERE / name).read_text().splitlines()]


def fits(box, pad, goal):
    lo, hi = box
    return 0 <= pad and lo <= hi and 10000 * (hi - lo + pad) ** 2 <= goal


def branches(order):
    for row in rows(f"distance{order}.txt"):
        mode, arg, bits, degree, iters, low, high, *values = row
        require(int(degree) == order, "wrong order")
        require((int(bits), int(iters)) == ((240, 7) if order == 12 else (192, 6)), "settings")
        a, b, c, d = map(F, values)
        require(a < b < c < d, "launch intervals must be ordered and disjoint")
        require(0 < F(low) <= F(high) <= F(1, 160000000000), "gap range")
        yield mode, F(arg), F(low), F(high), ((a, b), (c, d))


def unit(order, goal):
    item, = [pair for kind, p, lo, hi, pair in branches(order)
             if kind == "p" and p == 1 and lo == hi == goal]
    return item


def check_decimals():
    # Printed bounds for F(0), then the inverse at final spin 10^-6.
    for way, target, lower, upper in [
        ("f", 0, "0.00000180361783257874027526", "0.00000180361783257874027534"),
        ("i", F(1, 10**6), "-0.00000080361783217299812523", "-0.00000080361783217299812515"),
    ]:
        row, = [r for r in rows("probe12.txt") if r[:6] == ["p","1","240","12","7",way]
                and F(r[6]) == F(r[7]) == target]
        require(F(lower) <= F(row[8]) < F(row[9]) <= F(upper), "decimal enclosure")
    # Both short decimal intervals are inside the corresponding enlarged boxes.
    pad = F("9.99e-15")
    boxes = unit(8, F("1e-24"))
    text = [("-0.000001803619841","-0.000001803619822"),
            ("-0.000001803615841","-0.000001803615822")]
    for (a, b), (l, r) in zip(boxes, text, strict=True):
        require(b-a < F("3e-18") and fits((a,b),pad,F("1e-24")), "width or padding")
        require(a-pad <= F(l) <= a < b <= F(r) <= b+pad, "decimal interval")
        require(not fits((a,b),F("1e-14"),F("1e-24")), "unjustified extra padding")
    for box in unit(12, F("1e-44")):
        require(fits(box,F("9.3e-25"),F("1e-44")), "high precision example")
    for box in unit(12, F("1e-50")):
        require(not fits(box,0,F("1e-50")), "width test must fail at this precision")
    print("All displayed bounds and both negative padding controls passed.")


def main():
    for order, total, points, passed in [(6,140,112,108),(8,168,140,134),(12,22,20,16)]:
        data = list(branches(order))
        tests = [fits(box,0,lo) for _,_,lo,hi,pair in data if lo == hi for box in pair]
        require((2*len(data),len(tests),sum(tests)) == (total,points,passed), "rounding totals")
        print(f"Order {order}: {passed}/{points} point-target boxes pass at zero padding.")
    check_decimals()


if __name__ == "__main__":
    main()

"""Reproduce the rounded sites and sign table using the optional generator."""

from pathlib import Path
from fractions import Fraction as F
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import propose as p  # noqa: E402


def enclosed(a, d=6):
    f = 10**d
    n = (a.n * f + p.C // 2) // p.C
    assert 2 * (abs(n * p.C - a.n * f) + a.e * f) < p.C
    i, k = divmod(abs(n), f)
    return ("-" if n < 0 else "") + f"{i}.{k:0{d}d}"


def sign(x):
    assert x.sign() != 0
    return "+" if x.n > 0 else "-"


def run():
    lowest = None
    for name, (z, roots) in p.inputs().items():
        chart = p.Chart([p.ev(int(c)).grow(1 << 57) for c in name], z)
        if name == "1234":
            r = p.radius(tuple(map(int, name)), z)
            print("site radius numerator", r)
            print("sites", *(enclosed(p.B(a, r)) for a in z))
            print("normalized", *(enclosed(a) for a in chart.x), enclosed(chart.l))
        line = []
        for h, rs in enumerate(roots):
            for i, root in enumerate(rs):
                a, b, table, _ = p.calculate(chart, h == 0, root)
                cubic = p.fit(p.CUB, lambda j: table[j - 1][0])
                quartic = p.fit(p.QUART, lambda j: table[j - 1][1])
                second = p.rem(quartic, cubic)
                first = p.rem(cubic, second)
                k = p.rem(second, first)[0]
                ratio = F(abs(k.n), k.e)
                if lowest is None or ratio < lowest[0]:
                    lowest = (ratio, name, h, i)
                t = p.B(root, 1 << (70 if h == 0 else 77))
                if name == "1234":
                    q = chart.low(1, t)[1 if h == 0 else 0]
                    print(
                        "direction",
                        h,
                        i,
                        enclosed(t),
                        sign(q),
                        sign(a) if h == 0 else ".",
                        sign(b),
                        sign(k),
                    )
                line.append(sign(k))
        print(name, "".join(line))
    print("smallest ratio", int(lowest[0]), lowest[1:], "floor")


if __name__ == "__main__":
    run()

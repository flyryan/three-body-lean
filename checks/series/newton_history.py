"""Draw the interval midpoints in a 49-unit visit list from newton_propose.py.

The graph is for display. Use the Lean program and newton_disks.py to
check the count, the proposed intervals and the underlying trajectory.
"""

import sys
from fractions import Fraction
from itertools import pairwise
from math import log10
from pathlib import Path

INK = "#122d44"
MUTED = "#4a6176"
LIGHT = "#d4e0e9"
BLUE = "#11689d"
ORANGE = "#b14616"
TOP = 165
LEFT = 121
DX = 38
WIDTH = DX * 27


def read_visits(path):
    label, _, *lines = Path(path).read_text().splitlines()
    if label != "27 49" or len(lines) != 27:
        raise ValueError("expected the 27 visits through time 49")
    records = []
    for row in lines:
        pair, a, b, c, d = row.split()
        t = (Fraction(a) + Fraction(b)) / 2
        gap = (Fraction(c) + Fraction(d)) / 2
        if not (0 < t < 49 and 0 < gap < Fraction(3, 5) and pair in {"13", "23"}):
            raise ValueError("invalid visit")
        records.append((pair, float(t), float(gap)))
    if any(u[1] >= v[1] for u, v in pairwise(records)):
        raise ValueError("visits out of order")
    return records


def plot(visits):
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1180 551" width="1180" height="551" role="img" aria-labelledby="t d">',
        '<title id="t">The closest distance on each of 27 visits</title>',
        '<desc id="d">The ninth visit is closest. A and C approach three times in a row on visits twenty, twenty-one and twenty-two. A and B always stay at least 0.6 units apart.</desc>',
        '<rect width="1180" height="551" fill="#ffffff"/>',
        '<g font-family="Arial, Liberation Sans, sans-serif">',
    ]

    def label(x, y, s, size=16, fill=MUTED, anchor="middle", weight=400):
        svg.append(
            f'<text x="{x:g}" y="{y:g}" font-size="{size}" fill="{fill}" text-anchor="{anchor}" font-weight="{weight}">{s}</text>'
        )

    def line(x, y, a, b, color=LIGHT, width=1):
        svg.append(
            f'<path d="M{x:g} {y:g} L{a:g} {b:g}" stroke="{color}" stroke-width="{width}"/>'
        )

    def point(x, y, pair):
        if pair == "13":
            svg.append(f'<circle cx="{x:g}" cy="{y:g}" r="7.5" fill="{BLUE}"/>')
        else:
            svg.append(f'<path d="M{x:g} {y - 9:g}l9 9 -9 9 -9 -9Z" fill="{ORANGE}"/>')

    def height(x):
        return TOP + 97 * log10(0.6 / x)

    label(31, 39, "How close did the bodies come on each visit?", 28, INK, "start", 700)
    label(
        31,
        69,
        "Longer lines mean closer approaches. Each full step down the scale divides the distance by ten.",
        18,
        MUTED,
        "start",
    )
    for p, x, name in [("13", 845, "A–C"), ("23", 1013, "B–C")]:
        n = sum(item[0] == p for item in visits)
        point(x, 34, p)
        label(x + 17, 40, f"{name}  {n} visits", 17, INK, "start", 700)
    label(31, 112, "Time", 16, INK, "start", 700)
    label(31, 148, "Visit", 16, INK, "start", 700)
    for lo, hi, fill in [(0, 12, "#ebf2f6"), (12, 24, "#dceaf2"), (24, 49, "#ebf2f6")]:
        x = LEFT + DX * sum(t <= lo for _, t, _ in visits)
        width = DX * sum(lo < t <= hi for _, t, _ in visits)
        svg.append(
            f'<rect x="{x + 1:g}" y="88" width="{width - 2:g}" height="34" fill="{fill}"/>'
        )
        label(x + width / 2, 111, f"{lo} to {hi}", 16, INK, "middle", 700)
        if hi < 49:
            line(x + width, 122, x + width, 492)
    for i in range(4):
        z = 0.6 * 10 ** (-i)
        y = height(z)
        line(LEFT, y, LEFT + WIDTH, y, ("#7490a6" if i == 0 else LIGHT), 1.5)
        label(LEFT - 13, y + 6, f"{z:.{i + 1}f}", 17)
    best = min(range(27), key=lambda i: visits[i][2])
    for i, (p, t, d) in enumerate(visits):
        x = LEFT + (i + 0.5) * DX
        y = height(d)
        color = BLUE if p == "13" else ORANGE
        label(x, 148, i + 1, 16, INK, "middle", 700 if i == best else 400)
        line(x, TOP, x, y, color, 4)
        point(x, y, p)
        if i == best:
            line(x + 17, y, x + 55, y, ORANGE, 2)
            label(
                x + 65,
                y + 6,
                f"Closest at time {t:.5f}  ·  {d:.8f} units",
                18,
                ORANGE,
                "start",
                700,
            )
    x = LEFT + 20.5 * DX
    line(x - 38, 201, x - 38, 233, BLUE, 1.5)
    line(x + 38, 201, x + 38, 233, BLUE, 1.5)
    line(x - 38, 233, x + 38, 233, BLUE, 1.5)
    line(x, 233, x, 384, BLUE, 1.2)
    label(x, 408, "Three A–C visits in a row", 17, BLUE, "middle", 700)
    line(31, 504, 1148, 504)
    label(
        31,
        533,
        "A and B stay at least 0.6 units apart throughout. Columns are evenly spaced by visit number.",
        17,
        INK,
        "start",
    )
    svg.append("</g></svg>")
    return "\n".join(svg)


if __name__ == "__main__":
    print(plot(read_visits(sys.argv[1])))

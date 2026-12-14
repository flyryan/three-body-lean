"""Plot sampled coordinates from the Pythagorean certificate for illustration."""

import argparse
from fractions import Fraction
from html import escape
from itertools import islice
from pathlib import Path


def boundaries(file):
    t = Fraction()
    with file.open() as f:
        for row in f:
            k, h, *_ = row.split()
            panel = list(islice(f, 12))
            if len(panel) != 12:
                raise ValueError("truncated data")
            coordinates = [
                int(line.partition(" ")[0].strip() or "0") / (1 << int(k))
                for j, line in enumerate(panel[:9])
                if j % 3 != 2
            ]
            yield float(t), coordinates
            t += Fraction(h)
    if t != 72:
        raise ValueError("unexpected time")


colors = ("#ac3c16", "#006359", "#535ac6")
fg = "#152d41"
bg = "#fafaf8"
faint = "#516371"


def draw(file, target):
    data = list(boundaries(file))
    if len(data) != 3896 or data[0][1] != [1, 3, -2, -1, 1, -1]:
        raise ValueError("expected the published orbit")
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1170 558" width="1170" height="558" role="img" aria-labelledby="title desc">',
        '<title id="title">Burrau’s triangle from release to permanent escape</title>',
        '<desc id="desc">The three bodies start at rest, repeatedly pass very close to each other, then mass 3 flies northeast as masses 4 and 5 orbit one another and drift southwest. Each panel has its own scale.</desc>',
        f'<rect width="1170" height="558" fill="{bg}"/>',
        '<g font-family="Helvetica, Arial, sans-serif">',
    ]
    put = lines.append

    def text(x, y, s, size=18, c=fg, weight=400, align="middle"):
        put(
            f'<text x="{x}" y="{y}" text-anchor="{align}" fill="{c}" font-size="{size}" font-weight="{weight}">{escape(s)}</text>'
        )

    def line(x, y, w, z, c=fg, sw=1):
        put(
            f'<path d="M{x} {y}L{w} {z}" stroke="{c}" stroke-width="{sw}" fill="none"/>'
        )

    def dot(x, y, c, r):
        put(
            f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{c}" stroke="{bg}" stroke-width="1.8"/>'
        )

    text(28, 39, "Burrau’s triangle", 27, fg, 700, "start")
    for i, c in enumerate(colors):
        dot(764 + 139 * i, 31, c, 7 + i)
        text(780 + 139 * i, 38, "Mass " + str(i + 3), 20, c, 700, "start")
    line(28, 62, 1142, 62, "#c4d0d6")
    for x in (391, 778):
        line(x, 85, x, 530, "#c4d0d6")
    for i, (x, title, subtitle) in enumerate(
        (
            (196, "At rest", "Time 0"),
            (585, "Close encounters", "Time 0 to 60"),
            (974, "Permanent escape", "Time 0 to 72"),
        )
    ):
        text(x, 106, title, 22, fg, 700)
        text(x, 134, subtitle, 18, faint)

    def mapped(row, i, cx, cy, scale):
        return cx + scale * row[2 * i], cy - scale * row[2 * i + 1]

    start = [mapped(data[0][1], i, 231, 390, 67) for i in range(3)]
    for i, (x, y) in enumerate(start):
        line(x, y, *start[(i + 1) % 3], fg, 2.25)
    put(f'<path d="M278 390v-20h20" fill="none" stroke="{fg}" stroke-width="1.7"/>')
    for i, (x, y) in enumerate(start):
        dot(x, y, colors[i], 12 + i)
    for x, y, w in ((196, 420, 3), (320, 267, 4), (176, 245, 5)):
        text(x, y + 10, str(w), 22, fg, 700)

    def paths(samples, x, y, s, width, opacity, marked):
        for i in (2, 1, 0):
            coords = [mapped(row, i, x, y, s) for _, row in samples]
            points = " ".join(f"{a:.2f},{b:.2f}" for a, b in coords)
            put(
                f'<polyline points="{points}" stroke="{colors[i]}" stroke-opacity="{opacity}" stroke-width="{width}" stroke-linecap="round" stroke-linejoin="round" fill="none"/>'
            )
            if marked:
                dot(*coords[-1], colors[i], 5 + i)

    paths([a for a in data if a[0] <= 60], 583, 273, 38, 1.85, 0.76, True)
    paths(data, 949, 387, 9.65, 2, 0.88, True)
    line(1012, 164, 978, 164, colors[0], 1.4)
    text(966, 170, "Escapes", 18, colors[0], 700, "end")
    line(937, 458, 974, 445, fg, 1.4)
    text(981, 449, "Bound pair", 18, fg, 700, "start")
    for x, s, k in ((196, 67, 1), (585, 38, 2), (974, 9.65, 10)):
        a = x - s * k / 2
        b = x + s * k / 2
        line(a, 493, b, 493, fg, 2)
        for u in (a, b):
            line(u, 488, u, 498, fg, 2)
        text(x, 524, str(k) + (" unit" if k == 1 else " units"), 18, faint)
    put("</g></svg>")
    target.write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trajectory", type=Path)
    parser.add_argument("svg", type=Path)
    args = parser.parse_args()
    draw(args.trajectory, args.svg)

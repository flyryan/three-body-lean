"""Plot the output of newton_disks.py and the polynomial centers.

All graphics use floating point samples for display. The calculations
that check the errors and count encounters are separate.
"""

import sys
from math import dist, hypot
from pathlib import Path

from flint import arb as R
from flint import ctx
from newton_disks import PAIRS, parse, require

INK = "#132941"
BODY = "#354660"
MUTED = "#62778d"
LIGHT = "#d9e3ee"
COLORS = ("#71859b", "#b44717", "#09659d")
LEFT = 67
RIGHT = 1100
BASE = 367


def point(t, d):
    return LEFT + t * (RIGHT - LEFT) / 12, BASE - 48 * d


def tag(pair):
    return "ABC"[pair[0]] + "–" + "ABC"[pair[1]]


def shrink(pts):
    """Remove nearly straight intermediate pieces for a small SVG."""
    if len(pts) < 3:
        return pts
    x, y = pts[0]
    u, v = pts[-1]
    a, b = v - y, x - u
    den = hypot(a, b)
    gap, i = max(
        (abs(a * (xx - x) + b * (yy - y)), j) for j, (xx, yy) in enumerate(pts[1:-1], 1)
    )
    if gap <= 0.16 * den:
        return [pts[0], pts[-1]]
    return shrink(pts[: i + 1])[:-1] + shrink(pts[i:])


def series(name):
    ctx.prec = 144
    curves = [[] for _ in PAIRS]
    t = 0
    for step, p in parse(name):
        for j in range(17):
            q = [float(f(R(j) / 16)) for f in p]
            tn = float(R(t) + R(step) * j / 16)
            for k, (a, b) in enumerate(PAIRS):
                g = dist(q[3 * a : 3 * a + 3], q[3 * b : 3 * b + 3])
                require(0 < g < 6 and 0 <= tn <= 12, "plot range")
                curves[k].append(point(tn, g))
        t += step
    require(t == 12, "plot end")
    return [shrink(c) for c in curves]


def render(file, report):
    events = []
    for line in Path(report).read_text().splitlines():
        if line.startswith("min "):
            name, ts, ds = line.split("[")
            pair = tuple(int(s) - 1 for s in name.split()[1])
            events.append((pair, float(ts.split()[0]), float(ds.split()[0])))
    require(len(events) == 7, "need the seven checked minima")
    rows = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1140" height="608" viewBox="0 0 1140 608" role="img" aria-labelledby="title description">',
        '<title id="title">Seven close approaches in twelve units of time</title>',
        '<desc id="description">The graph shows all three pair distances. B and C pass below 0.6 four times and A and C three times. A and B stay above 0.6. The closest pass is number five, with a gap near 0.00853.</desc>',
        '<rect width="1140" height="608" fill="#f8fafc"/>',
        '<g font-family="Arial, Liberation Sans, sans-serif">',
    ]

    def text(x, y, s, size=17, c=BODY, anchor="middle", weight=400):
        rows.append(
            f'<text x="{x:g}" y="{y:g}" font-size="{size}" fill="{c}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>'
        )

    def line(x, y, u, v, c=LIGHT, r=1, style=""):
        rows.append(
            f'<path d="M{x:g} {y:g}L{u:g} {v:g}" stroke="{c}" stroke-width="{r}"{style}/>'
        )

    def pin(x, y, i, c):
        rows.append(f'<circle cx="{x:g}" cy="{y:g}" r="12" fill="{c}"/>')
        text(x, y + 5.5, str(i), 16, "#fff", "middle", 700)

    text(
        34, 40, "Seven close approaches in twelve units of time", 28, INK, "start", 700
    )
    text(
        34,
        69,
        "Each curve shows the distance between two bodies. The shaded band marks distances below 0.6.",
        18,
        BODY,
        "start",
    )
    for k, j in enumerate([0, 2, 1]):
        x = 815 + k * 102
        line(
            x,
            33,
            x + 28,
            33,
            COLORS[j],
            3.5,
            ' stroke-dasharray="6 4"' if j == 0 else "",
        )
        text(x + 35, 39, tag(PAIRS[j]), 18, COLORS[j], "start", 700)
    for g in range(6):
        _, y = point(0, g)
        line(LEFT, y, RIGHT, y, LIGHT if g else MUTED, 1.2)
        text(LEFT - 13, y + 5, str(g), 16, MUTED, "end")
    b = point(0, 0.6)[1]
    rows.append(
        f'<rect x="{LEFT}" y="{b:g}" width="{RIGHT - LEFT}" height="{BASE - b:g}" fill="#f3e7c7"/>'
    )
    line(LEFT, b, RIGHT, b, "#88641a", 1.4, ' stroke-dasharray="5 5"')
    text(LEFT - 11, b + 5, "0.6", 15, "#805a0d", "end", 700)
    for n in range(13):
        x, _ = point(n, 0)
        line(x, BASE, x, BASE + 5, MUTED)
        text(x, BASE + 23, str(n), 16, MUTED)
    text(LEFT - 19, BASE + 23, "Time", 15, BODY, "end", 700)
    text(LEFT, BASE + 57, "Pass", 16, BODY, "start", 700)
    for k, data in enumerate(series(file)):
        pts = " ".join(f"{x:.2f},{y:.2f}" for x, y in data)
        dash = ' stroke-dasharray="6 5"' if k == 0 else ""
        rows.append(
            f'<polyline points="{pts}" fill="none" stroke="{COLORS[k]}" stroke-width="2.8" stroke-linejoin="round"{dash}/>'
        )
    line(34, 452, 1106, 452)
    for i, (pair, t, g) in enumerate(events, 1):
        x, y = point(t, g)
        c = COLORS[PAIRS.index(pair)]
        line(x, y, x, BASE + 4, c, 1.1, ' stroke-dasharray="2 3"')
        line(x, BASE + 29, x, 406, c, 1.1, ' stroke-dasharray="2 3"')
        rows.append(
            f'<circle cx="{x:g}" cy="{y:g}" r="4.6" fill="{c}" stroke="#fff" stroke-width="1.8"/>'
        )
        pin(x, 419, i, c)
        u = 193 + 139 * (i - 1)
        pin(u - 28, 484, i, c)
        text(u + 12, 490, tag(pair), 17, c, "middle", 700)
        text(u, 526, f"{t:.6f}", 17)
        text(u, 564, f"{g:.6f}", 18, INK if i != 5 else c, "middle", 700)
    text(34, 490, "Pair", 17, INK, "start", 700)
    text(34, 526, "Time", 17, INK, "start", 700)
    text(34, 564, "Min. gap", 17, INK, "start", 700)
    text(
        34,
        594,
        "The fifth pass is the closest. Times and distances in the table are rounded to six decimal places.",
        16,
        BODY,
        "start",
    )
    return "\n".join([*rows, "</g>", "</svg>", ""])


if __name__ == "__main__":
    print(render(*sys.argv[1:]), end="")

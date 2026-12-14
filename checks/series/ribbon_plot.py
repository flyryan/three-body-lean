"""Draw two event times from the exact prediction table printed by RunRibbon."""

import sys
from fractions import Fraction as Q
from html import escape
from pathlib import Path

from ribbon_reader_check import S, check, evalpoly, rows

BLUE = "#0054A3"
RED = "#9D3619"
INK = "#12283A"
MUTE = "#415971"
SMALL = "#53677B"
WHITE = "#FFFFFF"
U = (Q(-1), Q("0.821637"))


def picture(path):
    table = list(rows(path))
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1056" height="526" viewBox="0 0 1056 526" role="img" aria-labelledby="title desc">',
        '<title id="title">Two different launches give almost identical first encounter times</title>',
        '<desc id="desc">The velocity multipliers negative one and positive 0.821637 give the same first encounter time to ten decimal places. The fourth times are about twenty millionths of a time unit apart.</desc>',
        '<rect width="1056" height="526" rx="14" fill="#FAFCFF"/>',
        '<g font-family="Arial, Helvetica, sans-serif">',
    ]

    def text(x, y, s, size=16, color=INK, anchor="start", weight=400):
        out.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" text-anchor="{anchor}" font-weight="{weight}" fill="{color}">{escape(s)}</text>'
        )

    def line(x, y, X, Y, c="#D8E2EB", w=1, dash=""):
        extra = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(
            f'<path d="M{x:.2f} {y:.2f} L{X:.2f} {Y:.2f}" stroke="{c}" stroke-width="{w}"{extra}/>'
        )

    def mark(x, y, j):
        if j == 0:
            out.append(
                f'<circle cx="{x:.2f}" cy="{y:.2f}" r="7" fill="{BLUE}" stroke="{WHITE}" stroke-width="2"/>'
            )
        else:
            out.append(
                f'<path d="M{x:.2f} {y - 9:.2f}l9 9 -9 9 -9 -9z" fill="{RED}" stroke="{WHITE}" stroke-width="2"/>'
            )

    text(36, 41, "Why a second measurement matters", 27, INK, weight=700)
    text(
        36,
        71,
        "Each curve shows how the encounter time shifts from a release at rest, in millionths of a time unit.",
        18,
        MUTE,
    )
    for j, label in enumerate(
        ["Reversed launch (−1)", "Slower forward launch (+0.821637)"]
    ):
        x = (46, 331)[j]
        mark(x, 108, j)
        text(x + 17, 114, label, 18, (BLUE, RED)[j], weight=700)
    for i, left, title, low, high, levels, places, expected in [
        (
            0,
            85,
            "First encounter",
            -2,
            20,
            (0, 5, 10, 15, 20),
            10,
            (18793464531, 18793464531),
        ),
        (
            6,
            596,
            "Fourth encounter",
            -50,
            10,
            (-50, -40, -30, -20, -10, 0, 10),
            6,
            (6897679, 6897699),
        ),
    ]:
        c, r = table[i]

        def value(z, c=c):
            return evalpoly(c, z / 2) / S

        def x(z, left=left):
            return left + float(z + 2) * 104

        def y(z, c=c, low=low, high=high, value=value):
            delta = float((value(z) - Q(c[0], S)) * 10**6)
            check(low <= delta <= high, "point outside axes")
            return 403 - (delta - low) * 196 / (high - low)

        text(left, 159, title, 22, INK, weight=700)
        for v in levels:
            yp = 403 - (v - low) * 196 / (high - low)
            line(
                left,
                yp,
                left + 416,
                yp,
                "#99AEC1" if v == 0 else "#D4DFEB",
                1.5 if v == 0 else 1,
            )
            text(left - 13, yp + 5, str(v).replace("-", "−"), 16, SMALL, "end")
        for v in range(-2, 3):
            line(x(v), 403, x(v), 409, "#91A6B8")
            text(x(v), 429, str(v).replace("-", "−"), 16, SMALL, "middle")
        text(left + 208, 459, "Velocity multiplier", 17, MUTE, "middle")
        dots = " ".join(
            f"{x(z):.2f},{y(z):.2f}" for z in (Q(k, 100) for k in range(-200, 201))
        )
        out.append(
            f'<polyline points="{dots}" fill="none" stroke="#263E54" stroke-width="3.5" stroke-linejoin="round"/>'
        )
        for j, z in enumerate(U):
            col = (BLUE, RED)[j]
            line(x(z), y(z), x(z), 403, col, 2, "5 4")
            mark(x(z), y(z), j)
            for d in (-1, 1):
                check(
                    abs((value(z) + d * Q(r, S)) * 10**places - expected[j]) < Q(1, 2),
                    "rounded time",
                )
            mark(left + 9 + j * 208, 490, j)
            text(
                left + 24 + j * 208,
                496,
                f"{float(value(z)):.{places}f}",
                18,
                col,
                weight=700,
            )
    out.append("</g></svg>")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    print(picture(Path(sys.argv[1])), end="")

"""Print the static diagram for docs/Precision.md.

Both curves are evaluated with fractions. Only the drawing coordinates
are rounded. The center of the band is not an observed trajectory.
"""
from fractions import Fraction as F
from locator import TRIALS, MARGIN, MID, forecast, location, split

scale = 10**15
ink, blue, teal, orange = "#142a43", "#214f92", "#00665c", "#ad441c"
left, right = 84, 729
marks = {n: (location(n) - MID) * scale for n in TRIALS}
changes = [(split(n) - MID) * scale for n in TRIALS[:-1]]
radius = MARGIN * scale


def pt(x):
    return f"{float(x):.3f}".rstrip("0").rstrip(".")


def text(x, y, words, size=20, color=ink, anchor="start", weight=400):
    print(f'<text x="{pt(x)}" y="{pt(y)}" font-size="{size}" text-anchor="{anchor}" '
          f'font-weight="{weight}" fill="{color}">{words}</text>')


def path(d, stroke, width=2, fill="none", style=""):
    print(f'<path d="{d}" stroke="{stroke}" stroke-width="{width}" '
          f'fill="{fill}"{style}/>')


def chart(a, b, top, bottom, ticks, zoom):
    def h(x):
        return left + F(right-left, b-a) * (x-a)

    def v(y):
        return bottom - F(bottom-top, 155) * y

    def interval(x):
        return [q * scale**2 for q in forecast(MID + x/scale)[1]]

    # Between these breakpoints each endpoint is a quadratic or zero.
    cuts = set(changes)
    for m in marks.values():
        cuts.update((m-radius, m, m+radius))
    knots = [F(a), *sorted(x for x in cuts if a < x < b), F(b)]
    spans = dict(zip(knots, map(interval, knots)))

    def curve(xs, i):
        pieces = [pt(h(xs[0])) + " " + pt(v(spans[xs[0]][i]))]
        for x0, x1 in zip(xs, xs[1:]):
            mid = (x0+x1)/2
            y0, y1 = spans[x0][i], spans[x1][i]
            cy = 2*interval(mid)[i] - (y0+y1)/2
            # Check the quadratic at a fourth point before drawing.
            if (9*y0+6*cy+y1)/16 != interval((3*x0+x1)/4)[i]:
                raise ValueError("unexpected change of formula")
            pieces.append(f"Q{pt(h(mid))} {pt(v(cy))} {pt(h(x1))} {pt(v(y1))}")
        return "".join(pieces)

    if not zoom:
        print(f'<rect x="{pt(h(-46))}" y="{top}" width="{pt(h(35)-h(-46))}" '
              f'height="{bottom-top}" rx="3" fill="#f9dfc8"/>')
    for y in (0, 70, 140):
        text(left-13, v(y)+7, y, 19, anchor="end")
        path(f"M{left} {pt(v(y))}H{right}", "#a0b2c4" if y == 0 else "#d5dfe9", 1.6)
    for x in ticks:
        text(h(x), bottom+28, str(x).replace("-", "−"), 19, anchor="middle")
    lo, hi = curve(knots, 0), curve(knots[::-1], 1)
    path("M"+lo+"L"+hi+"Z", "none", 0, "#7eb5d9" if zoom else blue)
    for line in (lo, hi):
        path("M"+line, blue, 1.6 if zoom else 1)
    if zoom:
        for n in (19640, 19639):
            xx = h(marks[n])
            path(f"M{pt(xx)} {bottom-6}l-8 -13h16Z", "none", 0, teal)
            text(xx, bottom-34, f"{n:,}", 22, teal, "middle", 700)
        u, w = spans[F(0)] if F(0) in spans else interval(F(0))
        x = h(0)
        path(f"M{pt(x)} {top}V{bottom}", orange, 2, style=' stroke-dasharray="6 5"')
        path(f"M{pt(x)} {pt(v(w))}V{pt(v(u))}", orange, 6)
        text(x+10, top+17, "Midpoint", 20, orange, weight=700)
        text(x+10, v(w)-8, "58–73", 20, orange, weight=700)


def main():
    print('<svg xmlns="http://www.w3.org/2000/svg" width="780" height="668" '
          'viewBox="0 0 780 668" role="img" aria-labelledby="title desc">')
    print('<title id="title">The smallest future distance for each sideways velocity</title>')
    print('<desc id="desc">The blue band encloses the minimum. It reaches zero in 22 '
          'separate regions. At the midpoint the closest pass has index 19,639 '
          'and the minimum is strictly between 58 and 73 times ten to the minus 30.</desc>')
    print('<rect width="780" height="668" rx="12" fill="#f8fafc"/>')
    print('<g font-family="Arial, Helvetica, sans-serif">')
    text(31, 40, "Closest distance in units of 10⁻³⁰", 28, weight=700)
    text(31, 74, "The blue band covers all allowed outward speeds.", 22)
    chart(-500, 500, 94, 236, [-500, -250, 0, 250, 500], False)
    text(31, 316, "Two of the 22 collision settings", 26, weight=700)
    text(31, 349, "The shaded interval above, enlarged. Labels give pass indices.", 21)
    chart(-46, 35, 374, 566, [-40, -30, -20, -10, 0, 10, 20, 30], True)
    text(390, 639, "Change in sideways velocity from the midpoint, in units of 10⁻¹⁵",
         21, ink, "middle")
    print('</g></svg>')


if __name__ == "__main__":
    main()

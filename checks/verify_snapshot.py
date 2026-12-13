"""Numerical reconstruction of the 3-4-5 example in docs/Snapshots.md.

The inverse solve uses relative positions and floating-point RK4. Replay each
candidate in absolute coordinates using independent decimal arithmetic. Lean
proves uniqueness and coarse bounds separately. The digits here are estimates.
"""

from argparse import ArgumentParser
from decimal import Decimal as D
from decimal import localcontext
from math import hypot
from pathlib import Path

from verify_expanding import advance, require, twice_area


def add(x, v, h):
    return tuple(i + h * j for i, j in zip(x, v))


def force(x):
    """Accelerations of bodies 2 and 3 relative to body 1."""
    a, b, c, d = x[:4]
    i = (a * a + b * b) ** -1.5
    j = (c * c + d * d) ** -1.5
    k = ((c - a) ** 2 + (d - b) ** 2) ** -1.5
    return x[4:] + (
        -5 * a * i + (c - a) * k - c * j,
        -5 * b * i + (d - b) * k - d * j,
        -4 * c * j - 2 * ((c - a) * k + a * i),
        -4 * d * j - 2 * ((d - b) * k + b * i),
    )


def step(x, dt):
    a = force(x)
    b = force(add(x, a, dt / 2))
    c = force(add(x, b, dt / 2))
    d = force(add(x, c, dt))
    return add(x, (i + 2 * j + 2 * k + l for i, j, k, l in zip(a, b, c, d)), dt / 6)


def release(params, timed):
    x, y, z = params
    # Start at (0,0), (d,0), (d*x,d*y), with all three velocities zero.
    d = z if timed else (6 + 2 / hypot(x - 1, y) + 3 / hypot(x, y)) / 2
    return (d, 0.0, d * x, d * y, 0.0, 0.0, 0.0, 0.0), (9.0 if timed else z)


def shoot(params, timed, n):
    state, time = release(params, timed)
    if min(time, state[0], state[3]) <= 0:
        raise ValueError("invalid parameters")
    for _ in range(n):
        state = step(state, time / n)
        a, b, c, d = state[:4]
        if a * d <= b * c:
            raise ValueError("past alignment")
    return (hypot(a, b) - 3, hypot(c - a, d - b) - 4, hypot(c, d) - 5), state


def solve(rows):
    """Eliminate the three unknowns in one Newton correction with pivoting."""
    for i in range(3):
        k = max(range(i, 3), key=lambda k: abs(rows[k][i]))
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [a / rows[i][i] for a in rows[i]]
        for j in range(3):
            if i != j:
                rows[j] = [a - rows[j][i] * b for a, b in zip(rows[j], rows[i])]
    return tuple(r[3] for r in rows)


def size(v):
    return max(map(abs, v))


def recover(params, timed, n):
    """Adjust the starting shape and either the time or the initial length."""
    for _ in range(18):
        res, state = shoot(params, timed, n)
        if size(res) < 2e-12:
            return params, state
        columns = []
        for i in range(3):
            h = 1e-6
            p = list(params)
            p[i] += h
            plus, _ = shoot(p, timed, n)
            columns.append([(a - b) / h for a, b in zip(plus, res)])
        change = solve([list(r) for r in zip(*columns, res)])
        for j in range(16):
            trial = add(params, change, -(2.0**-j))
            try:
                test, _ = shoot(trial, timed, n)
            except ValueError:
                continue
            if size(test) < size(res):
                params = trial
                break
        else:
            raise ArithmeticError("search stalled")
    raise ArithmeticError("failed to converge")


TARGET = tuple(map(D, (0, 0, 3, 0, 3, 4)))


def orient(initial, end):
    """Make side 12 horizontal at arrival. Keep the center fixed at (3/2, 2/3)."""
    a, b = end[:2]
    c, s = a / hypot(a, b), b / hypot(a, b)
    x1, y1, x2, y2 = initial[:4]
    x0, y0 = (2 * x1 + x2) / 6, (2 * y1 + y2) / 6
    for x, y in ((0, 0), (x1, y1), (x2, y2)):
        yield 1.5 + c * (x - x0) + s * (y - y0)
        yield 2 / 3 + c * (y - y0) - s * (x - x0)


def replay(params, timed, end, n):
    initial, time = release(params, timed)
    pos = tuple(D(str(x)) for x in orient(initial, end))
    state = pos + (D(0),) * 6
    dt = D(str(time)) / n
    frames = [pos]
    for i in range(1, n + 1):
        state = advance(state, dt)
        if i % (n // 64) == 0:
            frames.append(state[:6])
        require(twice_area(state) > 0, "nonpositive signed area at a replay sample")
    residual = size([a - b for a, b in zip(state, TARGET)])
    x, y = initial[2:4]
    energy = -(6 / initial[0] + 2 / hypot(x - initial[0], y) + 3 / hypot(x, y))
    require(residual < D("1e-7"), "endpoint mismatch")
    if timed:
        require(-2 < energy < -1 / 8 and time == 9, "outside the time example")
    else:
        require(abs(energy + 2) < 1e-11 and 0 < time < 9, "outside the energy example")
    kinetic = (
        sum(
            m * sum(k * k for k in state[i + 6 : i + 8])
            for i, m in zip((0, 2, 4), (3, 2, 1))
        )
        / 2
    )
    require(abs(float(kinetic) - 3.1 - energy) < 1e-7, "arrival kinetic energy")
    return tuple(map(float, pos + state[6:])) + (time, energy), residual, frames


def check(timed):
    p = (1.0, 4 / 3, 9.0 if timed else 3.0)
    last = None
    for n in (128, 512, 2048):
        p, end = recover(p, timed, n)
        record, res, frames = replay(p, timed, end, 2 * n)
        if last is not None:
            difference = size(a - b for a, b in zip(record, last))
            require(difference < 1e-7, "refined estimates disagree")
        print(
            f"{n:4} inverse steps, {2 * n:4} replay steps, max endpoint error {res:.3E}"
        )
        last = record
    require(difference < 1e-9 and res < D("1e-10"), "finest grid check")
    print(f"Maximum change after last refinement {difference:.3E}")
    print(f"Flight time {record[12]:.9f}, energy {record[13]:.9f}")
    for i in (0, 2, 4):
        print(
            f"Mass {3 - i // 2} starts at ({record[i]:.8f}, {record[i + 1]:.8f}) "
            f"and arrives with velocity ({record[i + 6]:.8f}, {record[i + 7]:.8f})"
        )
    return frames


def figure(results):
    """Identical spatial scales. Dots mark half of the elapsed time."""
    content = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 608" width="1080" height="608" role="img" aria-labelledby="label description">',
        '<title id="label">Two falls from rest to the same right triangle</title>',
        '<desc id="description">At energy minus two the release triangle lies closer to the target than for a trip of nine time units. Each panel uses identical scales.</desc>',
        '<rect width="1080" height="608" fill="#f8fafc"/>',
        '<path d="M540 32V522 M40 539H1040" fill="none" stroke="#cad4df" stroke-width="2"/>',
        '<g font-family="Arial, Liberation Sans, sans-serif" fill="#122333">',
    ]
    colors = ("#0763ad", "#a84119", "#017060")
    captions = (
        ("Energy fixed at −2", "Time ≈ 4.07172"),
        ("Time fixed at 9", "Energy ≈ −1.34550"),
    )
    for i, frames in enumerate(results):
        cx = 270 + i * 540
        title, subtitle = captions[i]
        content.extend(
            [
                f'<text x="{cx}" y="47" font-size="27" text-anchor="middle" font-weight="700">{title}</text>',
                f'<text x="{cx}" y="79" font-size="22" text-anchor="middle" fill="#465c70">{subtitle}</text>',
            ]
        )

        def xy(q, j, cx=cx):
            return f"{cx + 46 * (float(q[2 * j]) - 1.8):.2f},{437 - 46 * float(q[2 * j + 1]):.2f}"

        def points(frame):
            return " ".join(xy(frame, j) for j in range(3))

        content.extend(
            [
                f'<polygon points="{points(frames[0])}" fill="none" stroke="#758597" stroke-width="2.2" stroke-dasharray="6 6"/>',
                f'<polygon points="{points(TARGET)}" fill="#e1eaf3" stroke="#62778b" stroke-width="2.5"/>',
            ]
        )
        for j, col in enumerate(colors):
            pts = " ".join(xy(q, j) for q in frames)
            content.append(
                f'<polyline points="{pts}" fill="none" stroke="{col}" stroke-width="3" stroke-linejoin="round"/>'
            )
            x, y = xy(frames[32], j).split(",")
            content.append(f'<circle cx="{x}" cy="{y}" r="3.6" fill="{col}"/>')
            x, y = xy(frames[0], j).split(",")
            content.append(
                f'<circle cx="{x}" cy="{y}" r="5.8" fill="#f8fafc" stroke="{col}" stroke-width="3"/>'
            )
            x, y = xy(TARGET, j).split(",")
            content.extend(
                [
                    f'<circle cx="{x}" cy="{y}" r="16" fill="{col}"/>',
                    f'<text x="{x}" y="{float(y) + 7}" font-size="20" font-weight="700" text-anchor="middle" fill="white">{3 - j}</text>',
                ]
            )
    content.extend(
        [
            '<circle cx="108" cy="573" r="5.8" fill="#f8fafc" stroke="#41576c" stroke-width="3"/>',
            '<text x="128" y="580" font-size="20">Released at rest</text>',
            '<path d="M346 573h60" stroke="#41576c" stroke-width="3"/>',
            '<circle cx="376" cy="573" r="5" fill="#41576c"/>',
            '<text x="418" y="580" font-size="20">Halfway through the fall</text>',
            '<circle cx="729" cy="573" r="14" fill="#41576c"/>',
            '<text x="729" y="579" font-size="17" text-anchor="middle" fill="white">3</text>',
            '<text x="754" y="580" font-size="20">Mass at observation</text>',
            "</g>",
            "</svg>",
        ]
    )
    return "\n".join(content) + "\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--svg", type=Path, help="write the two trajectories as SVG")
    args = parser.parse_args()
    with localcontext() as ctx:
        ctx.prec = 38
        results = [check(False), check(True)]
    if args.svg:
        args.svg.write_text(figure(results), encoding="utf-8")


if __name__ == "__main__":
    main()

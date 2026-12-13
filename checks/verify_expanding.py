"""Independent decimal integration of the example in docs/MovingLineup.md.

The Lean argument uses inequalities from the starting data. This numerical
cross-check instead integrates Newton's equations in Cartesian coordinates.
Run with Python 3.10+ and the standard library.
"""

from decimal import Decimal as D, localcontext
from itertools import combinations

MASS = (3, 2, 1)
# Flat state vector x1,y1,x2,y2,x3,y3,vx1,vy1,vx2,vy2,vx3,vy3
INITIAL = tuple(map(D, (16, 12, 0, 0, 51, 0, 35, -12, 0, 0, 102, 0)))
PAIRS = tuple(combinations(range(3), 2))


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def gap(state, i, j):
    return tuple(state[2 * j + k] - state[2 * i + k] for k in (0, 1, 6, 7))


def field(state):
    acceleration = [D(0)] * 6
    for i, j in PAIRS:
        dx, dy, _, _ = gap(state, i, j)
        rr = dx * dx + dy * dy
        factor = 1 / (rr * rr.sqrt())
        for k, component in enumerate((dx, dy)):
            acceleration[2 * i + k] += MASS[j] * component * factor
            acceleration[2 * j + k] -= MASS[i] * component * factor
    return state[6:] + tuple(acceleration)


def shift(state, slope, dt):
    return tuple(q + dt * v for q, v in zip(state, slope))


def advance(state, dt):
    a = field(state)
    b = field(shift(state, a, dt / 2))
    c = field(shift(state, b, dt / 2))
    d = field(shift(state, c, dt))
    mean = tuple((w + 2 * x + 2 * y + z) / 6 for w, x, y, z in zip(a, b, c, d))
    return shift(state, mean, dt)


def twice_area(state):
    x, y, _, _ = gap(state, 1, 0)
    u, v, _, _ = gap(state, 1, 2)
    return y * u - x * v


def analyze(t, state):
    error = max(
        sum((state[k] - INITIAL[k] - t * INITIAL[k + 6]) ** 2 for k in (i, i + 1))
        for i in (0, 2, 4)
    ).sqrt()
    require(error < 1 / D(200), "straight-path estimate exceeded")
    for i, j in PAIRS:
        x, y, u, v = gap(state, i, j)
        require(x * u + y * v > 0, "a side stopped increasing at a sampled time")
    return error


def integrate(n):
    dt = 1 / D(n)
    state = INITIAL
    largest = D(0)
    for k in range(n):
        t = dt * k
        largest = max(largest, analyze(t, state))
        new = advance(state, dt)
        if twice_area(new) <= 0:
            lo, hi = D(0), dt
            for _ in range(62):
                mid = (lo + hi) / 2
                if twice_area(advance(state, mid)) > 0:
                    lo = mid
                else:
                    hi = mid
            offset = (lo + hi) / 2
            t += offset
            hit = advance(state, offset)
            largest = max(largest, analyze(t, hit))
            require(D(1199) / 1200 < t < 1, "outside proved time window")
            require(hit[2] < hit[0] < hit[4], "unexpected middle body")
            return t, largest, hit[:6]
        state = new
    raise AssertionError("no sign change by time 1")


def main():
    with localcontext() as context:
        context.prec = 40
        require(twice_area(INITIAL) == 612, "unexpected initial orientation")
        earlier = None
        for n in (512, 1024):
            time, error, positions = integrate(n)
            if earlier:
                require(abs(time - earlier[0]) < D("1e-12"), "inconsistent times")
                require(max(abs(a - b) for a, b in zip(positions, earlier[1])) < D("1e-10"),
                        "inconsistent positions")
            earlier = time, positions
            print(f"{n:4} steps per unit    first sign change near {time:.15f}")
            print(f"     maximum sampled deviation from the straight paths {error:.10f}")
            print("     x coordinates at alignment (bodies 1, 2, 3)",
                  tuple(f"{x:.10f}" for x in positions[::2]))
        print("Both numerical runs agree with the Lean conclusions at the sampled points.")


if __name__ == "__main__":
    main()

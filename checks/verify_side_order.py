"""Independent numerical check of the 1,2,3 release in BoxCrossing.lean.

This integrates the six Cartesian positions and velocities directly.
The existence, uniqueness of the crossing and rational bounds are Lean
theorems. The more precise time printed here is a numerical estimate.
"""
from decimal import Decimal as D, localcontext

ZERO = D(0)
MASSES = (1, 2, 3)
STATE = (D("-1e-9"), D(4), D(-3), ZERO, D(3), ZERO) + (ZERO,) * 6
LEFT = D("0.000375")
RIGHT = D("0.000548")
END = D("0.001")


def derivative(state):
    acc = [ZERO] * 6
    for i, j in ((0, 1), (0, 2), (1, 2)):
        x, y = (state[2 * j + k] - state[2 * i + k] for k in range(2))
        r = (x * x + y * y).sqrt()
        for k, force in enumerate((x / r**3, y / r**3)):
            acc[2 * i + k] += MASSES[j] * force
            acc[2 * j + k] -= MASSES[i] * force
    return state[6:] + tuple(acc)


def add(state, dt, rates):
    return tuple(x + dt * r for x, r in zip(state, rates, strict=True))


def simulate(t, steps):
    state = STATE
    dt = t / steps
    for _ in range(steps):
        a = derivative(state)
        b = derivative(add(state, dt / 2, a))
        c = derivative(add(state, dt / 2, b))
        d = derivative(add(state, dt, c))
        state = add(state, dt / 6, (w + 2 * x + 2 * y + z for w, x, y, z in zip(a, b, c, d, strict=True)))
    x, y, u, v, w, z = state[:6]
    first = (x - u)**2 + (y - v)**2
    second = (x - w)**2 + (y - z)**2
    base = (u - w)**2 + (v - z)**2
    twice_area = (u - x) * (z - y) - (w - x) * (v - y)
    if max(first, second) >= base or twice_area <= 0:
        raise ValueError("Unexpected base or orientation at sampled time")
    return first - second


def estimate(steps):
    for t in (ZERO, LEFT, RIGHT, END):
        gap = simulate(t, steps)
        if (gap < 0) != (t <= LEFT) or gap == 0:
            raise ValueError(f"Unexpected sign at {t}")
        if not -D("12e-9") + D("0.04") * t**2 <= gap <= -D("12e-9") + D("0.085") * t**2:
            raise ValueError(f"Sample outside the comparison bounds at {t}")
    lo, hi = LEFT, RIGHT
    for _ in range(62):
        mid = (lo + hi) / 2
        if simulate(mid, steps) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def main():
    with localcontext() as ctx:
        ctx.prec = 54
        rough, fine = estimate(4), estimate(8)
        if abs(rough - fine) >= D("1e-18"):
            raise ValueError("The two numerical estimates disagree")
        print(f"Numerical crossing time  {fine:.17f}")
        print(f"Lean proves a unique crossing strictly between {LEFT} and {RIGHT}.")
        print("The two numerical step sizes agree to within 1e-18.")


if __name__ == "__main__":
    main()

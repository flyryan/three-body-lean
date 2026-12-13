"""Evaluate the physical-to-auxiliary time bound on the seven-pass input.

No orbit, integration step, or estimate of a minimum pair distance is used.
All input arithmetic is exact until the first required square root.
"""

from dataclasses import dataclass

from equations import require
from flint import arb as R
from flint import ctx
from flint import fmpq as Q


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def bigger(x, y):
    if x > y or x == y:
        return x
    require(y > x, "unresolved max")
    return y


def smaller(x, y):
    return -bigger(-x, -y)


def strength(b):
    # Min of 12, 20 and 15 in this problem.
    return 12 * b**5 / 8


def radius(weight, b):
    u = strength(b)
    return smaller(b / (1024 * weight), u / (131072 * (weight + u) ** 2))


def gain(b):
    return (b / 8) ** 3 * (strength(b) / 16) ** 2 / 4


@dataclass(frozen=True)
class Horizon:
    time: int
    energy: Q
    inertia: Q
    radial: Q
    spin: Q
    reserve: Q
    floor: Q
    perimeter: R
    protection: R
    weight: Q
    width: Q
    reach: R


def seven(time=12):
    require(time >= 0, "nonnegative horizon")
    m = (Q(3), Q(4), Q(5))
    x = ((1, 3, 0), (-2, -1, 0), (1, -1, 0))
    v = (
        (Q(1, 10**6), 0, Q(1, 1000)),
        (Q(-3, 4 * 10**6), 0, Q(-2, 1000)),
        (0, 0, Q(1, 1000)),
    )
    for states in (x, v):
        require(
            all(dot(m, column) == 0 for column in zip(*states, strict=True)), "center"
        )
    c = tuple(m[i] * m[(i + 1) % 3] for i in range(3))
    r = (5, 3, 4)
    for i, distance in enumerate(r):
        dx = sub(x[(i + 1) % 3], x[i])
        require(dot(dx, dx) == distance**2, "edge lengths")
    total = sum(m)

    def inner(a, b):
        return sum(m[i] * dot(a[i], b[i]) for i in range(3))

    inertia = inner(x, x)
    radial = inner(x, v)
    energy = inner(v, v) / 2 - sum(a / b for a, b in zip(c, r, strict=True))
    # Component used in Seven.spin_value, with two orthogonal unit vectors.
    spin = sum(m[i] * (x[i][1] * v[i][2] - x[i][2] * v[i][1]) for i in range(3))
    require(
        spin == Q(3, 250) and inertia == 60 and radial == Q(9, 10**6), "initial checks"
    )
    j = spin**2 / 18
    a = min(inertia, j / (2 * (1 + abs(energy))))
    floor = a * (j / (j + (abs(radial) + abs(energy) * time) ** 2)) ** 2
    d = R(floor / (sum(c) / total)).sqrt() / 8
    cap = 2 * total * (d * abs(energy) + sum(c))
    entry = (cap / d).sqrt()
    momenta2 = [m[i] ** 2 * dot(v[i], v[i]) for i in range(3)]
    limits = [
        bigger(R(momenta2[i]).sqrt(), entry) + (c[i] + c[i - 1]) / d**2 * time
        for i in range(3)
    ]
    spectator = bigger(bigger(limits[0], limits[1]), limits[2])
    allowance = 1 + 12 * (spectator**2 + cap / d + cap)
    slope = allowance * (1 + R(3 * total / min(c)).sqrt())
    # SpatialVariance.Valid.variance, divided by the initial perimeter.
    size = sum(r) + Q(4, sum(r)) * sum(r[i - 1] * r[i] * momenta2[i] for i in range(3))
    phase = bigger(R(size), slope * (R(1 + inertia).sqrt() + slope * time))
    height = 1 / (1 + phase + time**2).sqrt()
    # Reversing all velocities preserves these bounds.
    b = smaller(R(1), smaller(height, 8 * d * height**3))
    weight = max(Q(1), sum(1 / q for q in m) + sum(c) + abs(energy))
    width = 1 / (20480 * weight)
    r0 = radius(weight, b)
    reach = bigger(r0, 2 * time / (gain(b) * r0**2))
    require(0 < b <= 1 and 0 < reach, "clock bounds")
    return Horizon(
        time, energy, inertia, radial, spin, j, floor, 8 * d, b, weight, width, reach
    )


def main():
    ctx.prec = 256
    p = seven()
    print(
        "Initial inertia, radial pairing, spin component:", p.inertia, p.radial, p.spin
    )
    print("Internal energy:", p.energy)
    print("Reserve j:", p.reserve)
    for label, value in [
        ("Inertia floor", p.floor),
        ("Perimeter floor", p.perimeter),
        ("Barrier floor", p.protection),
        ("Auxiliary duration bound", p.reach),
    ]:
        print(label, R(value).str(18))
    ctx.prec = 768
    q = seven()
    for a, b in (
        (p.perimeter, q.perimeter),
        (p.protection, q.protection),
        (p.reach, q.reach),
    ):
        require(a.contains(b), "precision check")


if __name__ == "__main__":
    main()

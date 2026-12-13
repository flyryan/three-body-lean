"""Check the original equations, collision law and physical clock coefficientwise."""

from equations import (
    I,
    add,
    dot,
    hamiltonian,
    hopf,
    parts,
    quarter_polar,
    require,
    scale,
)
from flint import fmpq as Q
from flint import fmpq_series as S
from recurrence import horner, jets


def vanishes(p, degree, name):
    require(p.prec > degree, f"insufficient precision for {name}: {p.prec}")
    for i in range(degree + 1):
        require(p[i] == 0, f"{name}: nonzero coefficient {i} = {p[i]}")


def check_physics(example, rows):
    degree = len(rows) - 1
    data = example.system
    v = jets(rows)
    y, z, x, h = parts(v)
    u = tuple(tuple(t / h for t in a) for a in y)
    w = tuple(tuple(t / h for t in b) for b in z)
    r = tuple(dot(a, a) for a in u)
    q = tuple(hopf(a) for a in u)
    T = x / h
    require(h[0] > 0 and T[0] == 0, "initial chart")
    vanishes(dot(v, v) - 1, degree, "unit sphere")
    vanishes(hamiltonian(data, v), degree, "energy constraint")
    for t in add(*q):
        vanishes(t, degree, "triangle closure")
    for t in add(*(quarter_polar(a, b) for a, b in zip(u, w, strict=True))):
        vanishes(t, degree, "gauge")
    for (a, b, c, d), p in zip(u, w, strict=True):
        vanishes(dot((-b, a, -d, c), p), degree, "horizontality")
    zeta = S([0, 1])
    k = data.width * sum(r) * h**7 / (1 - zeta**2)
    dt = T.derivative()
    ddt = dt.derivative()
    vanishes(dt - k * r[0] * r[1] * r[2], degree - 1, "physical time")
    # Newton's relative acceleration for q_i, after multiplying by T'^3.
    # Since T' = k*r_0*r_1*r_2, the singular r_i^(-3) cancels exactly.
    # This checks ordinary times at the level of series and is regular at
    # a binary. It does not assert finite Newtonian acceleration there.
    m = data.m
    force = [scale(data.G * (k * r[i - 1] * r[(i + 1) % 3]) ** 3, q[i]) for i in I]
    for i in I:
        j, k1 = (i + 1) % 3, (i + 2) % 3
        rhs = add(
            scale(-(m[i] + m[j]), force[i]), scale(m[k1], add(force[j], force[k1]))
        )
        for a, b in zip(q[i], rhs, strict=True):
            da = a.derivative()
            vanishes(da.derivative() * dt - da * ddt - b, degree - 2, "Newton")
    if example.contact is None:
        require(dt[0] > 0, "ordinary clock")
        return None
    i = example.contact
    require(r[i][0] == r[i][1] == 0 and r[i][2] > 0, "contact order")
    require(T[0] == T[1] == T[2] == 0 and T[3] > 0, "clock order")
    # Separation cubed / elapsed time squared tends to (9/2)G(m_i+m_j).
    ratio = r[i][2] ** 3 / T[3] ** 2
    require(ratio == Q(9, 2) * data.G * (m[i] + m[(i + 1) % 3]), "contact constant")
    w0 = tuple(t[0] for t in w[i])
    ray = scale(1 / dot(w0, w0), hopf(w0))
    require(tuple(t[2] / r[i][2] for t in q[i]) == ray, "contact direction")
    require(dot(ray, ray) == 1, "unit direction")
    return ratio, ray


def divide_interval(a, b):
    require(b[0] > 0, "uncertified denominator")
    endpoints = [x / y for x in a for y in b]
    return min(endpoints), max(endpoints)


def square_interval(a):
    x, y = a
    return (Q(0) if x <= 0 <= y else min(x * x, y * y), max(x * x, y * y))


def enclose_contact(example, rows, z):
    """Analytic tail estimate in each normalized coordinate, then interval ratios."""
    require(abs(z) < 1 and example.contact is not None, "point outside domain")
    v = horner(rows, z)
    i = example.contact
    R = Q(33, 32) * abs(z) ** len(rows) / (1 - abs(z))
    box = tuple((t - R, t + R) for t in v)
    root = box[4 * i : 4 * i + 4]
    raw_square = add(*(square_interval(a) for a in root))
    T = divide_interval(box[24], box[25])
    gap = divide_interval(raw_square, square_interval(box[25]))
    if z == 0:
        require(T == (0, 0) and gap == (0, 0), "central point not exact")
    else:
        require(
            gap[0] > 0 and ((z < 0 and T[1] < 0) or (z > 0 and T[0] > 0)),
            "straddling zero",
        )
        require((T[1] - T[0]) * 10**12 < abs(T[0]), "time too wide")
        require((gap[1] - gap[0]) * 10**12 < gap[0], "distance too wide")
    return R, T, gap

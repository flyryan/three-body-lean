"""Independent checks of the first distinguishing order at one collision.

Python 3.12, python-flint 0.9.0. Run python3 -B checks/research/impact_orders.py.
The rational comparisons are exact. For algebraic inputs a zero-containing
ball checks consistency. Lean supplies the exact equalities and the existence
of physical orbits. Both recurrences check all three Newton equations.
"""
from fractions import Fraction as F

from axial_threshold import R, ctx, dynamics, gap, make, split
from impact_jets import check, dot, jacobi, physical, predict, read, times


def rational_order(masses, scale, energy, d, w, x, y, z, order):
    def jets(direction, velocity):
        G, bodies = jacobi(masses, scale, direction, x, velocity, energy, 16)
        coeffs = physical(masses, G, bodies)
        readings = read(coeffs)
        check(readings == predict(masses, G, direction, x, velocity, energy),
              "independent readings")
        check(all(isinstance(c, F) for c in coeffs), "exact arithmetic")
        return coeffs, readings

    check(dot(y, y) == dot(z, z) and dot(x, y) == dot(x, z), "energy and dilation")
    a, p = jets(d, y)
    b, q = jets(w, z)
    check(a[:order] == b[:order] and a[order] != b[order], ("degree", order))
    j = order-5
    check(p[:j] == q[:j] and p[j] != q[j], ("reading", j+1))
    return a[order]-b[order]


def lower_orders():
    # Reverse the contact direction on the axis, or reverse one of
    # two transverse velocity components at a nonexceptional tilt.
    d = (F(1), F(0), F(0))
    u = (F(3,5), F(4,5), F(0))
    x = times(3, d)
    y = (F(2), F(1), F(4))
    z = (F(2), F(-1), F(4))
    count = 0
    for m in [(1,2,4), (3,4,5), (1,3,12), (1,4,3), (3,4,4)]:
        masses = tuple(map(F, m))
        for scale, energy in [(F(2), F(0)), (F(1), F(3,2)), (F(4,3), F(-1))]:
            if m[1] != m[2]:
                r = rational_order(masses, scale, energy, d, times(-1,d), x, y, y, 12)
                check((r > 0) == (m[1] > m[2]), "orientation")
                count += 2
            rational_order(masses, scale, energy, u, u, x, y, z, 13)
            count += 2
    print("PASS", count, "rational jets, first differences at 12 and 13")


def fourth(data):
    (a,b,c), d, radius, _, _ = data
    v = d[0]
    angular = (35*v**4-30*v**2+3)/8
    K = b*c
    moment = a*K*(b**3+c**3)/(b+c)**4
    eta = 2*K**3/(9*(b+c))
    return eta, K**4*moment*angular/radius**5


def small(x, label):
    check(x.contains(0) and x.rad() < R("1e-62"), label)


def test_pair(q,v):
    check(gap(q,v)<0, "strict obstruction")
    left, right = systems = tuple(map(make, split(q,v)))
    rate = sum(data[3] for data in systems).sqrt()
    energy = -sum(data[4] for data in systems)
    a, b = (dynamics(data, rate, energy, 16) for data in systems)
    eta, p = fourth(left)
    eta2, r = fourth(right)
    small(eta-eta2, "signature")
    check(p>0 and r<0, "quartic signs")
    for k in range(14):
        small(a[k]-b[k], ("lower degree", k))
    delta = a[14]-b[14]
    check(delta>0, "strict separation")
    small(delta-108*(p-r)/(1001*eta.root(3)**4), "fourth-moment law")
    return delta


if __name__ == "__main__":
    lower_orders()
    ctx.prec, ctx.cap = 640, 19
    near = F(6719348060616224, 10**15)
    cut = F(58999859661946019, 10**17)
    print("just above the cutoff, I[14] difference", test_pair(near,cut).str(18))
    count = 1
    for q in (F(672,100), F(7), F(8), F(20), F(100)):
        for v in (F(1,4), F(1,2), F(59,100), F(3,5), F(3,4), F(9,10)):
            if gap(q,v) < 0:
                test_pair(q,v)
                count += 1
    print("PASS", count, "distinct mass pairs, degree 14 and fourth-moment law")

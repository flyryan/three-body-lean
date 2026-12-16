"""Independent interval check of Axial.Trial.eight_example.

Use Python 3.12 and python-flint 0.9.0. The launch has masses (3,4,5)
and G=1. We use the regular coordinate and Picard enclosures from
collision_readout.py. The numerical reader receives just eight measured
scalars and a choice of G. The Lean proof establishes that the true
contact lies on the axis and is unique among *all* spatial alternatives.
Intervals in this script test the formulas, not that uniqueness theorem.
"""
from flint import arb as R, ctx

from collision_readout import check, coefficients, evaluate, invariants, tube
from first_record import measure, scalar_data


def integrate(degree, resolution):
    # Reflect (5,0,1) in the origin. Order the partners from left to right.
    # A is at -5, mass 5 at -1, mass 4 at 0. The BC centroid is at -5/9.
    m = tuple(map(R, (3, 5, 4)))
    e = -R(163)/20
    z = (R(1), R(0), R(-9), R(40)/9, R(4), R(1)/4, R(1)/5, R(0))
    step = R(1)/resolution
    for panel in range(1, 2*resolution+1):
        invariants(m, z, e)
        box = tube(m, z, step)
        check(box[3] > 0 and box[5] > 0 and box[6] > 0, "outer separation")
        check(box[0] > 0 or box[1] < 0, "possible earlier contact")
        rows = coefficients(m, z, degree-1)
        for row, bound in zip(rows, coefficients(m, box, degree)):
            row.append(bound[-1])
        end = evaluate(rows, step)
        if end[0] < 0:
            check(z[0] > 0 and box[1] < 0, "simple crossing")
            break
        check(end[0] > 0, "unresolved endpoint")
        z = end
    else:
        raise ArithmeticError("no contact in search interval")
    root = R(0).union(step)
    for _ in range(60):
        a = root.mid()
        next_root = root.intersection(a-evaluate(rows[:1], a)[0]/box[1])
        if next_root.rad() >= root.rad()*R("0.9"):
            break
        root = next_root
    check(0 < root < step, "interior contact")
    state = evaluate(rows, root)
    invariants(m, state, e)
    check(state[0].contains(0) and 0 < state[7] < R(4)/3, "time bracket")
    print("BC time", state[7].str(34), "bits", state[7].rel_accuracy_bits(),
          "panels", panel)
    return m, state


def read(record, gravity):
    """Solve the axial equations, recovering the two partners in spatial order."""
    I, D, eta, beta, delta, gamma, sigma, eighth = record
    U = -gamma*I/D
    marker = U**2*I

    def energy_spin(h):
        E = (beta-U+h/5)/2
        J2 = 10*I*beta-D**2-18*E*I-8*U*I
        return E, J2

    h = -(35*delta/6).sqrt()
    E, J2 = energy_spin(h)
    check(energy_spin(-h)[1] < 0 and J2.contains(0), "wrong energy branch")
    tide = (sigma+4*h**3/75)/(6*eta)
    contrast = I*tide/U
    q = 2/contrast-1
    pair = (marker*q**2*(1+q)/gravity**2).root(5)
    product = (9*eta*pair/(2*gravity**2)).root(3)
    a = pair/q
    mu = a*pair/(a+pair)
    radius = (I/mu).sqrt()
    speed = D/(mu*radius)
    curvature = (U**2*I+U*(2*D**2-J2))/I**2
    even = (R(3)/2*eta*curvature + R(3141)/67375*h**4
            + R(162)/55*eta*h*tide)
    signed = (eighth-even)*11/(135*eta)
    # In the reflected coordinates the geometric cosine is -1.
    # signed = G^2 * a * (b*c) * (c-b) / ((b+c)*radius^4).
    diff = signed*pair*radius**4/(gravity**2*a*product)
    near, far = (pair-diff)/2, (pair+diff)/2
    check((near*far).overlaps(product), "inconsistent signed coefficient")
    check(0 < q < R(6719)/1000 and near > 0 and far > 0, "mass tests")
    return a, near, far, E, J2, radius, speed, eighth-even


def trial(degree, resolution):
    m, state = integrate(degree, resolution)
    true = measure(*scalar_data(m, R(1), state))
    result = read(true, R(1))
    a, b, c, E, J2, radius, speed, residual = result
    check(a.contains(3) and b.contains(5) and c.contains(4), "recovered masses")
    check(E.overlaps(-R(163)/20) and abs(J2) < R(2)**-150, "invariants")
    check(radius.overlaps(state[3]) and speed.overlaps(state[4]), "exterior motion")
    check(min(x.rel_accuracy_bits() for x in (*true, a, b, c, residual)) >= 148,
          "insufficient precision")
    print("eight entries", *(x.str(14) for x in true))
    print("spectator, nearer, farther", *(x.str(24) for x in result[:3]))
    print("energy, squared spin, distance, outward speed", *(x.str(18) for x in result[3:7]))

    # Reverse the ray at contact while preserving the pair's internal
    # energy, the exterior position, velocity and the observing clock.
    # These are local data. They are not another run of the original launch.
    r = state[3]
    contact = (R(0), -((m[1]+m[2])/2).sqrt(), state[2], r,
               state[4], 1/r, 1/r, state[7])
    other = (m[0], m[2], m[1])
    invariants(other, contact, -R(163)/20)
    alt = measure(*scalar_data(other, R(1), contact))
    check(all(x.overlaps(y) for x, y in zip(true[:7], alt[:7])), "seven common entries")
    check(not true[7].overlaps(alt[7]), "indistinguishable eighth entries")
    opposite = read(alt, R(1))
    check(opposite[1].contains(4) and opposite[2].contains(5), "reversed partners")
    check(residual < 0 and residual.overlaps(-opposite[-1]), "orientation check")
    print("two signed residuals", residual.str(20), opposite[-1].str(20))
    scaled = read(true, R(32))
    check(all(x.overlaps(4*y) for x, y in zip(result[:3], scaled[:3])), "mass scaling")
    check(scaled[5].overlaps(2*radius) and scaled[6].overlaps(2*speed), "length scaling")
    return *state, *true, *result, *alt, *opposite, *scaled


def main():
    ctx.prec = 640
    ctx.cap = 22
    first = trial(72, 40)
    second = trial(90, 56)
    check(all(x.overlaps(y) for x, y in zip(first, second, strict=True)), "mesh comparison")
    print("All intervals overlap across both meshes.")


if __name__ == "__main__":
    main()

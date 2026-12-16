"""Scalar data at the first future collision of the rational unit-mass example.

Use Python 3.12 with python-flint 0.9.0. This independent numerical check
is outside Lean. The computation is interval Taylor integration in a
regular coordinate. Only Taylor coefficients of the clock and the moment
of inertia go to the reader. The inverse receives seven numbers and G.
The eighth number is also checked on two unequal-mass contacts.
"""
from flint import arb as R, arb_series as P, ctx
from collision_readout import check, coefficients, evaluate, invariants, locate, tube


def first(degree, panels_per_unit):
    """Integrate the initial data until the first positive-time BC contact."""
    G = R(245) / 968
    # Reflect the line and exchange the identical partners so A is on the left.
    # The helper uses G=1, so supply G times each physical mass. Its energy
    # diagnostic must then use G times the physical relative energy.
    masses = (G, G, G)
    energy = -G * 35 / 176
    w = R(25) / 132
    z = (R(1), w, 2*w*w-2*G, R(7)/4, R(1), R(4)/5, R(4)/9, R(0))
    step = R(1) / panels_per_unit
    for count in range(1, 16*panels_per_unit+1):
        invariants(masses, z, energy)
        box = tube(masses, z, step)
        check(box[3] > 0 and box[5] > 0 and box[6] > 0, "outer separation")
        check(box[0] > 0 or box[1] < 0, "possible earlier zero")
        rows = coefficients(masses, z, degree-1)
        for row, bound in zip(rows, coefficients(masses, box, degree)):
            row.append(bound[-1])
        end = evaluate(rows, step)
        if end[0] < 0:
            check(z[0] > 0 and box[1] < 0, "transverse contact")
            break
        check(end[0] > 0, "unresolved panel endpoint")
        z = end
    else:
        raise ArithmeticError("no contact in the search interval")
    root = R(0).union(step)
    for _ in range(80):
        u = root.mid()
        nxt = root.intersection(u-evaluate(rows[:1], u)[0]/box[1])
        if nxt.rad() >= root.rad()*R("0.9"):
            break
        root = nxt
    check(0 < root < step, "interior root")
    state = evaluate(rows, root)
    invariants(masses, state, energy)
    check(state[0].contains(0) and 0 < state[7] < 9, "time bracket")
    print("first BC collision", state[7].str(32), "panels", count,
          "bits", state[7].rel_accuracy_bits())
    return G, state


def scalar_data(masses, G, state):
    """The simulated instrument generates just t(s) and I(s)."""
    a, b, c = masses
    x, w, h, r, v, i, j, t = state
    check(x.contains(0), "center has to be a collision")
    pars = tuple(G*z for z in masses)
    data = coefficients(pars, (R(0), w, h, r, v, i, j, R(0)), 22)
    x, r, t = (P(data[k]) for k in (0, 3, 7))
    I = b*c/(b+c)*x**4 + a*(b+c)/(a+b+c)*r**2
    return t, I


def measure(t, I):
    """Use only the clock and inertia, with Taylor series centered at contact."""
    def drop(A, n):
        check(all(A[i].contains(0) for i in range(n)), "vanishing low terms")
        return P(list(A)[n:])

    x = P([0, 1])
    W = drop(t, 3)
    T = drop(t.derivative(), 2)
    D = drop(I.derivative(), 2)/(2*T)
    V = D.derivative()/T  # s^2 I''(t(s))/2
    J = W**2*V**3
    eta = J[0]
    check(eta > 0 and J[1].contains(0), "first limit")
    beta = J[2]*V[0]/(3*eta)
    H = V-beta*x**2
    C = drop((W**2*H**3/eta-1)*H**2, 4)
    delta = C[0]
    gamma = C[1]/(3*W[0]*H[0])
    sigma = (drop(C-delta-3*gamma*x*W*H, 2)*H)[0]
    Y = H-gamma*x**5*W
    Z = drop((W**2*Y**3/eta-1)*Y**2, 4)
    sixth = drop(drop(Z-delta, 2)*Y-sigma, 2)*Y
    return I[0], D[0], eta, beta, delta, gamma, sigma, sixth[0]


def recover(values, G):
    """Infer the masses and invariants for this record, with no total supplied."""
    I, D, eta, beta, delta, gamma, sigma = values
    U = -gamma*I/D
    H = (35*delta/6).sqrt()

    def candidate(h):
        E = (beta-U+h/5)/2
        return E, 10*I*beta-D*D-18*E*I-8*U*I

    E, spin = candidate(-H)
    check(candidate(H)[1] < 0, "other sign not excluded")
    check(spin.contains(0) and abs(spin) < R(2)**-192, "angular momentum")
    contrast = (sigma-4*H**3/75)*I/(6*eta*U)
    check(contrast > 0, "positive angular term")
    upper = 2/contrast-1
    ratio_bound = 288*eta/(U*U*I)
    # q=(b+c)/a satisfies q^2*(1+q) >= ratio_bound and q <= upper.
    # Find a lower bound without assuming q or the mass ratio in advance.
    lo, hi = R(0), upper.upper()
    for _ in range(192):
        mid = (lo+hi)/2
        if mid**2*(1+mid) < ratio_bound:
            lo = mid
        else:
            hi = mid
    check(lo**2*(1+lo) < ratio_bound and 0 < lo < upper, "mass-ratio bracket")
    q = lo.union(upper)
    pair = (U*U*I*q**2*(1+q)/G**2).root(5)
    product = (9*eta*pair/(2*G*G)).root(3)
    # The physical discriminant is nonnegative, even when the interval
    # straddles zero. Use a nonnegative upper bound on |b-c|.
    disc = pair*pair-4*product
    check(not disc < 0, "no physical mass pair")
    width = abs(disc).upper().sqrt()
    a = pair/q
    bc = (pair+(-width).union(width))/2
    reduced = a*pair/(a+pair)
    radius = (I/reduced).sqrt()
    velocity = D/(reduced*radius)
    return a, bc, E, spin, radius, velocity


def compare(masses, G, state):
    """Check the eighth coefficient with the actual signed third moment."""
    a, b, c = masses
    _, _, h, r, v, _, _, _ = state
    observed = measure(*scalar_data(masses, G, state))
    I, D, eta, beta, delta, gamma, sigma, eighth = observed
    total = a+b+c
    mu, nu = b*c/(b+c), a*(b+c)/total
    H = mu*h
    U = G*a*(b+c)/r
    E = H + nu*v*v/2-U
    gravity = G*total
    tide = 2*G*a/r**3
    curvature = nu*(gravity**2/r**4+2*gravity*v*v/r**3)
    # The reflected convention has A to the left and BC directed right.
    octupole = G*a*(c-b)/(b+c)/r**4
    skew = (R(3)/2*eta*curvature+R(3141)/67375*H**4
            + R(162)/55*eta*H*tide)
    signed = R(135)/11*eta*G*b*c*octupole
    expected = (nu*r*r, nu*r*v, 2*G**2*(b*c)**3/(9*(b+c)),
                2*E+U-H/5, R(6)/35*H**2, -U*D/I,
                6*eta*tide-4*H**3/75, skew+signed)
    for i, (x, y) in enumerate(zip(observed, expected), 1):
        check(x.overlaps(y) and x.rel_accuracy_bits() >= 225, f"entry {i}")
    if b != c:
        check(not eighth.overlaps(skew-signed), "reversed collision direction")
        check(not eighth.overlaps(skew), "omitted cubic term")
        print("residual after symmetric terms", (eighth-skew).str(17),
              "opposite sign and zero excluded")
    return observed


def main():
    ctx.prec = 640
    ctx.cap = 22
    records = []
    for degree, panels in ((78, 20), (90, 24)):
        G, state = first(degree, panels)
        record = compare((R(1),)*3, G, state)
        ans = recover(record[:7], G)
        a, bc, E, spin, radius, velocity = ans
        check(a.contains(1) and bc.contains(1), "masses")
        check(a.rel_accuracy_bits() >= 160 and bc.rel_accuracy_bits() >= 83, "mass precision")
        check(E.overlaps(-R(35)/176), "energy")
        check(radius.overlaps(state[3]) and velocity.overlaps(state[4]), "spectator")
        print("seven entries", *(x.str(14) for x in record[:7]))
        print("recovered a, b and c (one common interval for b and c)",
              a.str(24), bc.str(24))
        print("energy, squared spin, radius and radial velocity", *(x.str(16) for x in ans[2:]))
        records.append((*state, *record, *ans))
    check(all(x.overlaps(y) for x, y in zip(*records)), "independent mesh")
    # The two previously documented unequal encounters, integrated in
    # their respective time orientations. The eighth entry is time-even.
    for orientation in (1, -1):
        m, _, _, _, z, _ = locate(orientation, 125, 2048)
        compare(m, R(1), z)


if __name__ == "__main__":
    main()

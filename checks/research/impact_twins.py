"""Check the two tilted collisions independently by Newton's equations.

Run python3 -B checks/research/impact_twins.py with python-flint 0.9.0.
Lean proves existence of physical launches and the count of possible orbits.
Interval arithmetic tests the predicted equality and encloses a later
nonzero difference, without integrating from a guessed initial condition.
"""
from fractions import Fraction as Q

from axial_threshold import R, check, ctx, dynamics, real

LO = Q("1.8911017643038467315855949528583167157")
HI = LO + Q(1, 10**37)


def parameters(r):
    s = 4/(r**2+r+4)
    v = (s*r+(1-s)/r**2).sqrt()
    q = (r-1)/(1-v**3)
    check(0 < s < 1 and 0 < v < 1 and q > 0, "curve")
    return s, v, q


def residual(r):
    # Use the *unscaled* gap of the two responses. Its sign agrees
    # with the sign used in Lean because the dropped factor is positive.
    s, v, q = parameters(r)
    return (303*(1-r**2)/7 +
            147*q*((1-s)/3).sqrt()*(1-s/2-v**2+s*r/2)/2)


def narrow():
    lo, hi = LO, HI
    check(residual(real(lo)) > 0 and residual(real(hi)) < 0, "initial signs")
    for _ in range(320):
        mid = (lo+hi)/2
        h = residual(real(mid))
        if h > 0:
            lo = mid
        else:
            check(h < 0, "precision insufficient")
            hi = mid
    check(residual(real(lo)) > 0 and residual(real(hi)) < 0, "retained signs")
    check(hi-lo < Q(1, 10**133), "narrow bracket")
    r = R(real((lo+hi)/2), real((hi-lo)/2))
    check(r.contains(real(lo)) and r.contains(real(hi)), "outward enclosure")
    check(residual(r).contains(0), "bracket evaluation")
    return r


def close(x, label):
    check(x.contains(0) and x.rad() < R("1e-62"), label)


def contact(q,s):
    # Set G=I=U=1 at the collision. The pair lies along a negative
    # projection on the spectator's position, with squared cosine 1/3.
    a = ((1+q)/q**3).root(5)
    b = a*q*(1+(1-s).sqrt())/2
    c = a*q*s/(2*(1+(1-s).sqrt()))
    R0 = (1/a+1/(b+c)).sqrt()
    d = (-(R(1)/3).sqrt(), (R(2)/3).sqrt())
    light, heavy = c/(b+c), b/(b+c)
    cap = R0/2
    work = light/(R0-heavy*cap)+heavy/(R0+light*cap)
    check(0 < a < c < b and R0 > heavy*cap, "geometry and ordering")
    close(a*(b+c)/R0-1, "outer binding")
    close(a*(b+c)/(a+b+c)*R0**2-1, "inertia")
    close(4*b*c/(b+c)**2-s, "split")
    close((b+c)/a-q, "mass ratio")
    close(3*d[0]**2-1, "angle")
    return (a,b,c),d,R0,2*(a+b+c)*work/R0**2,b*c/cap


def show(n, x):
    print(n, x.str(24))


def compare():
    r = narrow()
    show("curve parameter", r)
    s, v, q = parameters(r)
    p = q*v**3/r
    check(p < q, "different mass ratios")
    close(1+q-r*(1+p), "ratio relation")
    systems = (contact(q,s), contact(p,s*r/v**2))
    for mass_ratio, (masses, d, radius, _, _) in zip((q,p), systems):
        show("pair to spectator mass ratio", mass_ratio)
        print("masses A, B, C", *(m.str(15) for m in masses))
        show("outer distance", radius)
    # Both systems meet the strict escape test. The velocities are radial
    # for the spectator, with the same positive dilation in both systems.
    rate = sum(d[3] for d in systems).sqrt()
    energy = -sum(d[4] for d in systems)
    show("common derivative of I", 2*rate)
    show("common centered energy", energy)
    X,Y = [dynamics(data, rate, energy, 20) for data in systems]
    close(X[0]-1, "I at contact")
    close(X[3]-2*rate, "derivative of I")
    for k in range(18):
        close(X[k]-Y[k], ("agreement test", k))
    gap = X[18]-Y[18]
    check(-R("0.000105") < gap < -R("0.000104"), "resolved higher term")
    show("difference at degree 18", gap)
    print("PASS interval overlap through 17 and strict separation at 18")


if __name__ == "__main__":
    ctx.prec = 1024
    ctx.cap = 24
    compare()

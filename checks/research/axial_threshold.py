"""Independent checks for the uniform axial threshold and its failure examples.

Python 3.12, python-flint 0.9.0.  Run from the repository root with
    python3 -B checks/research/axial_threshold.py

The first calculation is exact over the rationals. The second uses Arb
balls to check two local series in the cubic clock. It does not use the
closed formulas for the eight observations. A zero-containing interval
is a consistency check. Lean supplies the exact equalities and existence
of ordinary initial states, the escape conclusions and the universal bound.
"""
from fractions import Fraction as F

from flint import arb as R, arb_series as Series, ctx


def check(test, label):
    if not test:
        raise ArithmeticError(label)


def gap(q, v):
    x = q * (1-v**3)
    return 27*(1+x) - v**2*(3+x)*(3-2*x)**2


def bracket():
    # A degree-ten polynomial after removing 1-v. Interpolate a
    # homogeneous polynomial on each of two rational intervals using
    # forward differences, independently of the Lean integer tables.
    lo = F(6719348060616223, 10**15)
    hi = lo + F(1, 10**15)
    cut = F(58999859661946019, 10**17)
    for a, b in ((0, cut), (cut, 1)):
        values = []
        for i in range(12):
            v = (a+i*b)/(1+i)
            values.append(gap(lo, v)*(1+i)**10/(1-v))
        coefficients = [F(0)]*12
        basis = [F(1)]
        for j in range(12):
            for k, c in enumerate(basis):
                coefficients[k] += values[0]*c
            basis = [(x-j*y)/(j+1) for x,y in zip([0]+basis, basis+[0])]
            values = [y-x for x,y in zip(values,values[1:])]
        check(coefficients[-1] == 0, "degree")
        check(min(coefficients[:11]) > 0, "positive coefficients")
        for t in (F(1,2), F(3,5), F(6,7)):
            v = a*(1-t)+b*t
            value = sum(c*t**j*(1-t)**(10-j) for j,c in enumerate(coefficients[:11]))
            check((1-v)*value == gap(lo, v), "basis conversion")
    check(gap(hi, cut) < 0, "upper witness")
    print("Exact rational bracket", lo, hi, "width", hi-lo)


def split(q, v):
    x = q*(1-v**3)
    p = q*v**3/(1+x)
    gain = (3+x)*(3-2*x)**2
    s = -gap(q,v)/((1+x)*(gain-27))
    r = s*(1+x)/v**2
    check(0 < s < r < 1 and 0 < p < q, "admissible mass ratios")
    check(27*(1+x)*(1-s) == (v*v-s*(1+x))*gain, "signed magnitude")
    return (q,s,F(1)), (p,r,-(3+x)/(3*(1+x)))


def real(x):
    return R(x.numerator)/x.denominator


def make(data):
    # G=1, I=1 and outer potential=1 at contact.
    q, s, cosine2 = map(real, data)
    a = ((1+q)/q**3).root(5)
    b = a*q*(1+(1-s).sqrt())/2
    c = a*q*s/(2*(1+(1-s).sqrt()))
    radius = (1/a+1/(b+c)).sqrt()
    d = (R(1), R(0)) if data[2] == 1 else (-(-cosine2).sqrt(), (1+cosine2).sqrt())
    light, heavy = c/(b+c), b/(b+c)
    cap = radius/2
    work = light/(radius-heavy*cap) + heavy/(radius+light*cap)
    bill = 2*(a+b+c)*work/radius**2
    fee = b*c/cap
    check(a > 0 and b > c > 0 and radius > heavy*cap, "escape geometry")
    return (a,b,c), d, radius, bill, fee


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def pull(x):
    inv = 1/dot(x,x).sqrt()**3
    return [u*inv for u in x]


def dynamics(data, rate, energy, nmax):
    # z^3 = elapsed time. C-B = z^2 U. Y points from the pair center
    # to A. Determine one coefficient at a time by Newton's equations.
    (a,b,c), d, radius, bill, fee = data
    check(rate**2 > bill and energy+fee < 0, "escape inequalities")
    nu = a*(b+c)/(a+b+c)
    mu = b*c/(b+c)
    h = (energy+1-rate**2/2)/mu
    scale = (9*(b+c)/2).root(3)
    z2 = Series([0,0,1])
    U = [Series([scale*t]) for t in d]
    Y = [Series([radius,0,0,rate*radius]),Series([0])]
    for j in range(1,nmax+1):
        p = pull(U)
        left = pull([y+c/(b+c)*z2*u for y,u in zip(Y,U)])
        right = pull([y-b/(b+c)*z2*u for y,u in zip(Y,U)])
        r = [-9*(b+c)*w[j] for w in p]
        if j >= 4:
            r = [x+9*a*(v[j-4]-w[j-4]) for x,v,w in zip(r,right,left)]
        along = dot(r,d)
        if j == 2:
            check(along.contains(0), "resonance")
            radial = 9*h/(10*scale)
        else:
            radial = along/(j*(j+1)-6)
        for k in range(2):
            U[k][j] = radial*d[k]+(r[k]-along*d[k])/(j*(j+1))
            if j >= 6:
                Y[k][j] = (-9*(a+b+c)/(j*(j-3)) *
                           (b*left[k][j-6]+c*right[k][j-6])/(b+c))
    # Recompute all three accelerations in the barycentric frame.
    A = [(b+c)/(a+b+c)*y for y in Y]
    center = [-a/(a+b+c)*y for y in Y]
    B = [y-c/(b+c)*z2*u for y,u in zip(center,U)]
    C = [y+b/(b+c)*z2*u for y,u in zip(center,U)]
    masses, bodies = (a,b,c), (A,B,C)
    for i, X in enumerate(bodies):
        force = [Series([0]),Series([0])]
        for j, W in enumerate(bodies):
            if i == j:
                continue
            gap = [w-x for w,x in zip(W,X)]
            if i*j == 2:
                gap = [Series([u[k+2] for k in range(nmax-1)]) for u in gap]
                power = z2
            else:
                power = z2**3
            force = [s+9*power*masses[j]*p for s,p in zip(force,pull(gap))]
        for k in range(2):
            for j in range(nmax+1):
                error = j*(j-3)*X[k][j]-force[k][j]
                check(error.contains(0) and error.rad() < R("1e-62"), ("Newton",i,k,j))
    return sum(m*dot(X,X) for m,X in zip(masses,bodies))


def compare(q,v):
    systems = tuple(map(make,split(q,v)))
    rate = sum(data[3] for data in systems).sqrt()
    energy = -sum(data[4] for data in systems)
    print("q, v", q, v)
    print("common radial rate and energy",rate.str(16),energy.str(16))
    for m,d,*_ in systems:
        print("masses", *(x.str(14) for x in m), "cosine", d[0].str(14))
    first, second = (dynamics(data, rate, energy, 16) for data in systems)
    for j in range(14):
        diff = first[j]-second[j]
        check(diff.contains(0) and diff.rad() < R("1e-62"), ("agreement",j))
    diff = first[14]-second[14]
    check(not diff.contains(0), "first resolved difference")
    print("I degrees 0 through 13 overlap, degree 14 difference", diff.str(18))


if __name__ == "__main__":
    bracket()
    ctx.prec = 512
    ctx.cap = 19
    compare(F(672,100),F(59,100))
    compare(F(8),F(3,5))

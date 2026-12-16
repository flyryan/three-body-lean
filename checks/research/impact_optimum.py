"""Cross-check the worst mass split and the first threshold.

Run python3 -B checks/research/impact_optimum.py with the adjacent impact scripts.
Uses the standard library, exact rational intervals and the original squared
speed inequality. The Newton system includes a determinant in the physical
mass coordinates. This is a local check. Global optimality and uniqueness
are established separately by Lean, using supporting polynomials.
"""

from fractions import Fraction as F

from impact_order import linear, verify
from impact_splits import N, bound, dot, inverse, jet
from impact_twenty import Box, check, read_rows

RADIUS = F(1, 10**135)
SCALE = 10**154
SHARE = 486178721525869792013902539509145792410650450187419814895824
RATIO = 11701287937831214683541409849359812353545032947488639484239033338606949398292617144982032848540421894427060622554107284193


def equations(point):
    # s is the smaller share of the two lighter bodies. q is the heavy ratio.
    s, q, t = jet(jet(point))
    k = 1+s*(1-s)/(1-2*s)**2
    r = 11/q
    det, wide, thin = linear(k, r, t)
    a, n = wide/det, thin/det
    f = 278784*wide*det*t*(4*k*t-3*t)**3 - 25*(thin*r)**2
    pace = read_rows(a, n, t, k*t, s.lift)(3)/7082460
    g = pace**2 - (1+r/11)**2*((k-1)*t)**2 * a*t*n
    # At an interior stationary q, the two constraints have singular
    # Jacobian with respect to the other two coordinates.
    return f.v, g.v, f.d[0]*g.d[2]-f.d[2]*g.d[0]


def newton():
    x = tuple(map(F, (".48618", "11.701", ".0009103")))
    for _ in range(12):
        rows = equations(x)
        step = [dot(row, [r.v for r in rows]) for row in inverse(rows)]
        y = tuple(F(round(SCALE*(u-v)), SCALE) for u, v in zip(x, step))
        if x == y:
            return x
        x = y
    raise ValueError("Newton iteration stalled")


def enclose(x):
    rows = equations(x)
    b = inverse(rows)
    big = tuple(Box(y-6*RADIUS, y+6*RADIUS) for y in x)
    ext = equations(big)
    h = 0
    for i in N:
        row = [int(i == j)-dot(b[i], [f.d[j] for f in ext]) for j in N]
        h = max(h, sum(map(bound, row)))
    check(h < 1, "non-contractive derivative")
    for i in N:
        residual = dot(b[i], [f.v for f in rows])
        check(abs(residual)+RADIUS*h < RADIUS, "inclusion failure")
        for sign in (-1, 1):
            check(abs(5*sign*RADIUS+residual) > RADIUS+6*RADIUS*h,
                  "could not exclude shifted box")
    s, q, t = tuple(Box(y-RADIUS, y+RADIUS) for y in x)
    k = 1+s*(1-s)/(1-2*s)**2
    r = Box(11)/q
    den, wide, thin = linear(k, r, t)
    a, n = wide/den, thin/den
    check(a.l > 0 and n.l > 0 and t.l > 0 and (a+t*n).r < F(1,36), "branch")
    check(read_rows(a, n, t, k*t, Box)(3).l > 0, "wrong square-root sign")
    check(SHARE < 10**60*s.l and 10**60*s.r < SHARE+1, "share digits")
    check(RATIO < 10**120*q.l and 10**120*q.r < RATIO+1, "ratio digits")


def main():
    enclose(newton())
    print("Unique stationary root in the local box, all 6 shifted boxes excluded")
    print("smaller share 0." + str(SHARE))
    print("heavy ratio  " + str(RATIO)[:2] + "." + str(RATIO)[2:])
    # Independently decide orders either side for a fixed rounded split.
    s = F(SHARE, 10**60)
    k = 1+s*(1-s)/(1-2*s)**2
    for n in (6, 20, 40, 50):
        q = F(RATIO // 10**(120-n), 10**n)
        result = [verify(k, 11/(q+i*F(1, 10**n)))[0] for i in range(2)]
        check(result == [16, 18], "failed to straddle the transition")
        print(f"heavy-ratio mesh 10^-{n}   orders {result[0]}, {result[1]}")


if __name__ == "__main__":
    main()

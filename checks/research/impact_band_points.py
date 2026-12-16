"""Generate trial inputs for the kernel-checked million-unit certificates.

Only the rationals printed by this script enter Lean's sign tests. Decimal
arithmetic, starting guesses and the Newton search are outside the proof.
Run python3 -B checks/research/impact_band_points.py from the repository root.
"""

from decimal import Decimal as D, localcontext

from impact_band import EXAMPLES, TOTAL
from impact_order import linear


def forms(k, r, t, w=None):
    d, length = k*t, (4*k-3)*t
    z, a, n = linear(k, r, t)
    if w is None:
        w = (n/(length*z)).sqrt()
    load = ((d*(-1464120*t-44982)+t*(772632-233730*t))*z*z
            + n*((d*t*(2969400*t-1095444)+t*(t*(4953900*t-6181056)+227850)+113460)*z
                 + n*(d*t*t*(1834560*t-3100230)+t*(t*(t*(11589480-8965530*t)-379750)-257055)))
            + a*((d*(28224000*t-1095444)+t*(-4454100*t-6181056))*z
                 + n*(d*t*(27756540-78233400*t)+t*(t*(6923700*t+23178960)-1139250)-257055)
                 + a*(d*(-23020200*t-3100230)+t*(11589480-12634650*t))))
    f = 278784*a*t*length**3*z - 25*(n*r)**2
    c = 5*7082460*(d-t)*r*(11+r)*z
    g = 11616*length*load - c*(3*w*n-w**3*length*z)
    return f/2268**2, g/(11616*7082460*2268**2), w


def point(heavy, j, n=TOTAL, places=30):
    with localcontext() as ctx:
        ctx.prec = 3*places+10
        k, r = 1+D(j*(n-j))/(n-2*j)**2, D(11*n)/heavy
        t = D(".298517")/k
        step = D(10)**(-places)
        for _ in range(10):
            f, g, w = forms(k, r, t)
            df = (forms(k, r, t+step, w)[0]-forms(k, r, t-step, w)[0])/(2*step)
            t -= f/df
        f, g, w = forms(k, r, t)
        df = (forms(k, r, t+step, w)[0]-forms(k, r, t-step, w)[0])/(2*step)
        dg = (forms(k, r, t+step, w)[1]-forms(k, r, t-step, w)[1])/(2*step)
        if g > 0:
            t -= g/(2*dg)
            f, g, w = forms(k, r, t)
            if min(f, g) <= 0:
                raise ValueError("interior trial failed")
            row = [t, w]
        else:
            m = -df/dg
            if m <= 0:
                raise ValueError("exterior trial failed")
            row = [t, w, m]
        return tuple(int((x/step).to_integral_value()) for x in row)


def main():
    for a, (lo, hi) in EXAMPLES.items():
        for j in [lo-1, lo, hi, hi+1]:
            row = point(a, j)
            if (len(row) == 2) != (lo <= j <= hi):
                raise ValueError("trial disagrees with interval check")
            print(a, j, *row)


if __name__ == "__main__":
    main()

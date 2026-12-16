"""Independent interval check of the two changes in the number of exceptional ratios.

Run python3 -B checks/research/impact_splits.py with the adjacent impact scripts.
Standard library only. The three coordinates are the smaller light mass
fraction, the heavy mass divided by the light pair sum and the contact
parameter. The script uses the reduced polynomials shared with the proofs.
It solves two three-dimensional systems directly, including an implicitly
differentiated equation for the second threshold. The formal proof establishes
the global counts and its own shorter bounds independently.
"""

from fractions import Fraction as F

from impact_order import linear
from impact_exceptions import bracket, show
from impact_twenty import Box, check, read_rows

SCALE = 10**64
R = F(1, 10**45)
N = range(3)
# Starting guesses only. The final coordinates are certified by contraction.
SEEDS = ((".41668", "67.39", ".00781"), (".41874", "55.58", ".00853"))


def scalar(x, value):
    if isinstance(x, Jet):
        return Jet(scalar(x.v, value))
    return type(x)(value)


class Jet:
    """First derivatives. Nest once to obtain the derivatives of the third row."""
    __slots__ = ("v", "d")

    def __init__(self, v, d=None):
        self.v = v
        self.d = tuple(d) if d is not None else (scalar(v, 0),)*3

    def lift(self, x):
        return x if isinstance(x, Jet) else Jet(scalar(self.v, x))

    def __neg__(self):
        return Jet(-self.v, (-x for x in self.d))

    def __add__(self, x):
        x = self.lift(x)
        return Jet(self.v+x.v, (a+b for a, b in zip(self.d, x.d)))

    __radd__ = __add__

    def __sub__(self, x):
        return self+(-x)

    def __rsub__(self, x):
        return (-self)+x

    def __mul__(self, x):
        x = self.lift(x)
        return Jet(self.v*x.v, (a*x.v+self.v*b for a, b in zip(self.d, x.d)))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = self.lift(x)
        v = self.v/x.v
        return Jet(v, ((a-v*b)/x.v for a, b in zip(self.d, x.d)))

    def __rtruediv__(self, x):
        return self.lift(x)/self

    def __pow__(self, n):
        check(n > 0, "unexpected exponent")
        if n == 1:
            return self
        u = n*self.v**(n-1)
        return Jet(self.v**n, (u*a for a in self.d))


def jet(row):
    return [Jet(x, (scalar(x, int(i == j)) for j in N)) for i, x in enumerate(row)]


def equations(fold, point):
    s, q, t = jet(jet(point)) if fold else jet(point)
    k = 1+s*(1-s)/(1-2*s)**2
    r = 11/q
    det, wide, thin = linear(k, r, t)
    f = 278784*wide*det*t*(4*k*t-3*t)**3 - 25*(thin*r)**2
    p = read_rows(wide/det, thin/det, t, k*t, s.lift)
    u = p(8)
    if fold:
        # D_t u at fixed s along f=0, multiplied by the nonzero f_q.
        return f.v, u.v, f.d[1]*u.d[2]-f.d[2]*u.d[1]
    return f, u, p(4)*p(7)-p(5)*p(6)


def inverse(rows):
    a = [list(row.d)+[F(i == j) for j in N] for i, row in enumerate(rows)]
    for i in N:
        check(a[i][i] != 0, "zero pivot")
        a[i] = [u/a[i][i] for u in a[i]]
        for j in N:
            if i != j:
                a[j] = [u-a[j][i]*v for u, v in zip(a[j], a[i])]
    return [row[3:] for row in a]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def root(fold):
    x = tuple(map(F, SEEDS[fold]))
    for _ in range(10):
        rows = equations(fold, x)
        step = [dot(row, [r.v for r in rows]) for row in inverse(rows)]
        y = tuple(F(round(SCALE*(u-v)), SCALE) for u, v in zip(x, step))
        if x == y:
            return x
        x = y
    return x


def bound(x):
    return max(abs(x.l), abs(x.r))


def certify(fold, x):
    # For G(z) = z - B F(z), B the center inverse, bound ||DG|| on a
    # larger box. Use it for the radius-R test and all offset controls.
    rows = equations(fold, x)
    b = inverse(rows)
    large = tuple(Box(u-6*R, u+6*R) for u in x)
    ext = equations(fold, large)
    lipschitz = 0
    for i in N:
        row = [int(i == j)-dot(b[i], [f.d[j] for f in ext]) for j in N]
        lipschitz = max(lipschitz, sum(map(bound, row)))
    check(lipschitz < 1, "failed derivative bound")
    for i in N:
        residual = dot(b[i], [f.v for f in rows])
        check(abs(residual)+R*lipschitz < R, "failed inclusion")
        # For a putative zero y at distance between 4R and 6R, G(y)=y.
        # Its i-th coordinate cannot be 5R to either side to within R.
        for sign in (-1, 1):
            check(abs(5*sign*R+residual) > R+6*R*lipschitz, "accepted shifted box")
    check(ext[0].d[1].l > 0, "nonpositive offset derivative")
    f, u, g = ext

    def ds(z):
        return (z.d[0]*f.d[1]-z.d[1]*f.d[0])/f.d[1]

    def dt(z):
        return (z.d[2]*f.d[1]-z.d[1]*f.d[2])/f.d[1]

    check(ds(u).l > 0, "wrong direction across parameter")
    if fold:
        check(dt(g).l > 0, "expected a strict minimum")
    else:
        check(dt(u).r < 0 and dt(g).r < 0 and ds(g).r < 0, "wrong crossing signs")
    return tuple(Box(u-R, u+R) for u in x)


def check_location(fold, box):
    s, q, t = box
    k = 1+s*(1-s)/(1-2*s)**2
    r = Box(11)/q
    den, wide, thin = linear(k, r, t)
    a, n = wide/den, thin/den
    check(19 < 2*k.l and 2*k.r < 21, "parameter outside chart")
    check(7 < 1024*t.l and 2048*t.r < 21, "time outside chart")
    check(0 < a.l and 32*a.r < 1 and 0 < n.l and 0 < r.l and r.r < 1, "wrong branch")
    check(36*(a+t*n).r < 1, "shape")
    p = read_rows(a, n, t, k*t, Box)
    speed = p(3)*F(1, 7082460)
    strain = (1+r*F(1, 11))*(k-1)*t
    check(speed.l > 0 and (speed**2-a*n*t*strain**2).l > 0, "velocity")
    check(p(16).misses(), "stationary separation")
    if not fold:
        check(15 < 2048*t.l and t.r*4096 < 33, "moving branch")
    lo, hi = ((41668172271, 41668172272), (41873980355, 41873980358))[fold]
    check(lo < s.l*10**11 and s.r*10**11 < hi, "outside the formal enclosure")
    return k


def main():
    for fold in (False, True):
        box = certify(fold, root(fold))
        k = check_location(fold, box)
        print("stationary fold" if fold else "moving crossing")
        for name, x in zip(("share", "ratio", "parameter", "curvature"), (*box, k)):
            lo, hi = bracket(x)
            print(f"  {show(lo)} < {name} < {show(hi)}")
    print("2 contractions checked, 12 shifted boxes excluded")


if __name__ == "__main__":
    main()

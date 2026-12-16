"""An independent subdivision and arithmetic check for the order-20 cutoff.

Run python3 -B checks/research/impact_twenty.py. Standard library only, with
impact_ledger.py, impact_jets.py and the dependencies of impact_known.py. The proof is
entirely in Lean. This script shares the displayed polynomials with it.
It uses exact rational endpoints, no rounding or tree hints, and a
different split order. It also compares the normalizations against the
original contact coefficients at rational inputs. The off-shell probes
exercise polynomial identities, not the existence of physical motions.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random

from impact_ledger import Parser, body, check, formulas, sources, value


def source(suffix):
    return (sources() / ("SpaceFlyoutCoulombImpactKnown" + suffix + ".lean")).read_text(
        encoding="utf-8").replace("noncomputable def ", "def ")


BASE = Parser(body(source("Base"), "speed"), {}, "abmK").parse()
TENSOR = [Parser(body(source("WideP"), "slice" + str(k)), {}, "TD").parse() for k in range(3)]
RAW = "\n".join(source("Narrow" + str(i)) for i in range(3))
ROWS = {k: Parser(body(RAW, "P" + str(k)), {}, "aNTD").parse()
        for k in (*range(3, 12), *range(16, 20))}


def reciprocal():
    # 3 x 7 x 4 interpolation grid, all points strictly inside the box.
    for i, j, k in product(range(1, 4), range(1, 8), range(1, 5)):
        a, T, D = F(i, 400), F(j, 4), F(k, 5)
        den = 175 + 125*D*T - 21*D*T**2
        b = (225+75*D*T-a*(525+125*D*T))/(3*den)
        v = value(BASE, dict(a=a, b=b, m=1/T, K=1/(T*T*D)))
        data = [value(row, dict(T=T, D=D)) for row in TENSOR]
        check(min(data) > 0, "unexpected sign in the speed identity")
        h = sum((100*a)**n * (1-100*a)**(2-n) * w for n, w in enumerate(data))
        check(h == -144000*den**2*T**3*D*v, "reciprocal chart normalization")
    print("84 rational tensor checks passed")


def read_rows(a, N, T, D, literal=F):
    env = dict(a=a, N=N, T=T, D=D)

    @lru_cache(None)
    def at(k):
        return value(ROWS[k], env, literal)

    return at


def ledger():
    rows = formulas()
    rng = Random(170820)

    def sample():
        return F(rng.randrange(1, 20), rng.randrange(20, 97))

    for k in range(32):
        u, v, A, T, D = sample(), sample(), sample(), sample(), 1 + sample()
        p, q = sample(), sample()
        if k % 2:
            u, v = -u, -v
        if k % 3 == 0:
            p = 0
        if k % 5 == 0:
            q = 0
        a, b, m, K = u*u, v*v, -T, T*D
        at = read_rows(a, b/T, T, D)
        ratio = (12-36*(a+b)-10*m*(15*a+5*b-3))/11
        check(ratio != 0, "unusable trial")
        tau = u*v/A**3
        average = (T*at(3)-b*tau*(3541230*p*p+2832984*q*q))/(7082460*b)
        h = 5/(216*tau)
        r = (K-m*m)*A*A/b
        cusp = ratio*r

        def chart(sign):
            z = u + sign*v
            return dict(I=F(1), Λ=cusp, z=z, p=p, y=F(5, 2)*p*z+q*(u-sign*v),
                        V=average/tau-sign*cusp*A, a=sign*A,
                        g=h*ratio, h=h, w=m*A/v, r=r)

        plus, minus = chart(1), chart(-1)

        def diff(n):
            return (value(rows[n], plus) - value(rows[n], minus))/(cusp*h)

        for n in (*range(14), 16):
            check(diff(n) == 0, ("expected cancellation", k, n))
        check(1470*diff(15) == A*(p*at(4)+q*at(5))/11, "row 15")
        check(2618*v*diff(17) == u*A**2*T*(p*at(6)+q*at(7)), "row 17")

        def residue(n):
            return at(n)+tau*(at(n+1)*p*p+at(n+2)*p*q+at(n+3)*q*q)

        check(23156733600*u*v**3*diff(18) == A**4*T*residue(8)/4015, "row 18")
        check(836501265600*v**4*diff(20) == A**5*T*T*residue(16)/511, "row 20")
    print("32 rational row normalizations passed")


class Box:
    """Exact rational endpoints. Powers account for a possible crossing of zero."""
    __slots__ = ("l", "r")

    def __init__(self, a, b=None):
        self.l, self.r = F(a), F(a if b is None else b)
        check(self.l <= self.r, "unordered endpoints")

    def __add__(self, other):
        if not isinstance(other, Box):
            other = Box(other)
        return Box(self.l+other.l, self.r+other.r)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.r, -self.l)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return (-self)+other

    def __mul__(self, other):
        if not isinstance(other, Box):
            other = Box(other)
        four = (self.l*other.l, self.l*other.r, self.r*other.l, self.r*other.r)
        return Box(min(four), max(four))

    __rmul__ = __mul__

    def __pow__(self, n):
        check(n > 0, "nonpositive exponent")
        a, b = self.l**n, self.r**n
        return Box(0 if n % 2 == 0 and not self.misses() else min(a,b), max(a,b))

    def __truediv__(self, divisor):
        check(divisor.l > 0, "division by an interval covering zero")
        return self*Box(1/divisor.r, 1/divisor.l)

    def misses(self):
        return self.l > 0 or self.r < 0


def discard(a, T, D, last=True):
    N = ((525*D-125)*a-225*D+75)/(63+(375-525*D)*T)
    b = T*N
    g = 1-36*(a+b)+10*T*(15*a+5*b-3)
    if g.r < 0:
        return "pressure"
    if (278784*a*T*(4*D-3*T)**3-25*(N*g)**2).misses():
        return "gravity"
    at = read_rows(a, N, T, D, Box)
    if at(3).r < 0:
        return "speed"
    det = at(4)*at(7)-at(5)*at(6)
    if not at(8).misses() and (not last or not at(16).misses()):
        return None
    if det.misses():
        return "determinant"
    x, y = at(7), -at(6)

    def form(n):
        return at(n+1)*x**2+at(n+2)*x*y+at(n+3)*y**2

    if (form(8)*at(8)).l > 0:
        return "row 18"
    if last and (form(16)*at(16)).l > 0:
        return "row 20"
    if last and (form(8)*at(16)-form(16)*at(8)).misses():
        return "cross term"
    return None


def cover():
    counts = Counter()

    def visit(rectangle, depth):
        reason = discard(*rectangle)
        if reason:
            counts[reason] += 1
            return depth
        check(depth < 36, ("unresolved box", depth))
        side = (1, 2, 0)[depth % 3]
        a = rectangle[side]
        m = (a.l+a.r)/2
        return max(visit(rectangle[:side] + [child] + rectangle[side+1:], depth+1)
                   for child in (Box(a.l, m), Box(m, a.r)))

    depth = visit([Box(0, F(1, 32)), Box(0, F(1, 16)), Box(0, F(3, 8))], 0)
    print("all boxes excluded", sum(counts.values()), "leaves, depth", depth, dict(counts))


def controls():
    # Use only the coarse 1e-9 bounds of the independent 19-row witness.
    from impact_known import FLOORS

    _, _, z, t, _, A = [Box(F(k, 10**9), F(k+1, 10**9)) for k in FLOORS]
    a, v = ((z+t)*F(1, 2))**2, (z-t)*F(1, 2)
    T = F(9, 50)*v/A
    D = F(2743, 1800)*v/A
    check(0 < a.l <= a.r < F(1,32), "witness a")
    check(0 < T.l <= T.r < F(1,16), "witness T")
    check(0 < D.l <= D.r < F(3,8), "witness D")
    check(discard(a, T, D, False) is None, "discarded the order-19 witness early")
    check(discard(a, T, D), "order 20 should resolve the witness")
    print("witness retained before row 20 and excluded with it")


if __name__ == "__main__":
    reciprocal()
    ledger()
    controls()
    cover()

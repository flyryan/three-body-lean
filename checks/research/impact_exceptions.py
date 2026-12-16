"""Check the four special ratios when the lighter masses are 41 and 59.

Run python3 -B checks/research/impact_exceptions.py with the adjacent impact scripts.
Standard library only. No floating-point operations, additional tables or
third-party packages. The Lean proofs of the global counts and physical
implications are separate. This cross-check reuses the reduced equations
and checks the locations by a different method (a two-variable contraction
and rational Bernstein subdivision). It also checks the signs of the
physical tests throughout all four boxes and tries incorrect boxes.

In each row q = m_heavy / (m_light1 + m_light2). The internal parameter
t is a contact coordinate, not physical time. The bounds printed here have
more digits than the intervals in the formal proof. In a built Lean tree,
pass --run to compare the eight endpoint orders against MassOrder.lean.
"""

import argparse
from fractions import Fraction as F
import subprocess

from impact_order import linear, verify
from impact_twenty import Box, check, read_rows

K = 1 + F(41*59, (41-59)**2)
SCALE = 10**66
RADIUS = F(1, 10**46)
# Rough starting guesses for Newton iteration, not enclosures.
SEEDS = (("transition", "56.37", ".01219"),
         ("stationary-1", "59.27", ".01067"),
         ("moving", "81.04", ".00808"),
         ("stationary-2", "95.46", ".00725"))


def positive(x):
    return x.l > 0


def ratio(a, b):
    check(b.misses(), "denominator overlaps zero")
    return a/b if positive(b) else (-a)/(-b)


def jet(s):
    return s if isinstance(s, Jet) else Jet(s)


class Jet:
    """Value and both first derivatives with rational interval arithmetic."""
    __slots__ = ("v", "q", "t")

    def __init__(self, v, q=0, t=0):
        self.v, self.q, self.t = (x if isinstance(x, Box) else Box(x) for x in (v, q, t))

    def __add__(self, other):
        b = jet(other)
        return Jet(self.v+b.v, self.q+b.q, self.t+b.t)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.q, -self.t)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return (-self)+other

    def __mul__(self, other):
        b = jet(other)
        return Jet(self.v*b.v, self.v*b.q+self.q*b.v, self.v*b.t+self.t*b.v)

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = jet(other)
        v = ratio(self.v, b.v)
        return Jet(v, ratio(self.q-v*b.q, b.v), ratio(self.t-v*b.t, b.v))

    def __rtruediv__(self, other):
        return jet(other)/self

    def __pow__(self, n):
        check(n > 0, "unexpected exponent")
        a = self
        for _ in range(n-1):
            a = a*self
        return a


def equations(kind, q0, t0):
    q, t = Jet(q0, 1, 0), Jet(t0, 0, 1)
    r = 11/q
    den, wide, thin = linear(K, r, t)
    h = 278784*(4*K-3)**3
    f = h*t**4*wide*den - 25*(thin*r)**2
    if kind == "transition":
        # Differentiate the two-by-two elimination at fixed r.
        a, b, c = 150*t-36, t*(50*t-36), r-1+30*t
        d, e, g = 525*K*t-125, t*(525*K*t-375)-63, 225*K*t-75
        db, de = 100*t-36, 1050*K*t-375
        dden = 150*e+a*de-db*d-b*525*K
        dwide = 30*e+c*de-db*g-b*225*K
        dthin = 150*g+a*225*K-30*d-c*525*K
        ft = h*t**3*(4*wide*den+t*(dwide*den+wide*dden))-50*r**2*thin*dthin
        check(not (ft.v-f.t).misses(), "derivative identity")
        return f, ft
    p = read_rows(wide/den, thin/den, t, K*t, Jet)
    return f, (p(4)*p(7)-p(5)*p(6) if kind == "moving" else p(8))


def matrix(kind, q, t):
    f, g = equations(kind, q, t)
    det = f.q.l*g.t.l-f.t.l*g.q.l
    check(det != 0, "singular center")
    return (f.v.l, g.v.l), ((g.t.l/det, -f.t.l/det), (-g.q.l/det, f.q.l/det))


def root(kind, q, t):
    x = (F(q), F(t))
    for _ in range(8):
        (f, g), inv = matrix(kind, *x)
        y = tuple(F(round(SCALE*(a-u*f-v*g)), SCALE) for a, (u, v) in zip(x, inv))
        if x == y:
            return x
        x = y
    return x


def certify(kind, x):
    # With B = inverse of the derivative at the center x, use G = id - B F.
    # In the max norm, ||G(x)-x|| + R sup ||DG|| < R implies existence
    # and uniqueness in the box by contraction.
    (f, g), inv = matrix(kind, *x)
    box = tuple(Box(a-RADIUS, a+RADIUS) for a in x)
    u, v = equations(kind, *box)
    for i, (a, b) in enumerate(inv):
        row = (int(i == 0)-a*u.q-b*v.q, int(i == 1)-a*u.t-b*v.t)
        lip = sum(max(abs(z.l), abs(z.r)) for z in row)
        if abs(a*f+b*g) + RADIUS*lip >= RADIUS:
            return None
    return box


def check_room(kind, q, t):
    r = Box(11)/q
    det, wide, thin = linear(K, r, t)
    a, n = wide/det, thin/det
    b = t*n
    check(all(positive(x) for x in (r, t, a, b, F(1, 36)-a-b, F(1, 64)-t)), "geometry")
    p = read_rows(a, n, t, K*t, Box)
    pace, strain = p(3)*F(1, 7082460), (1+r*F(1, 11))*(K-1)*t
    check(positive(pace) and positive(pace**2-a*b*strain**2), "capacity")
    swing = p(4)*p(7)-p(5)*p(6)
    if kind == "transition":
        check(swing.misses() and p(8).misses(), "another exceptional order")
    elif kind == "moving":
        m = ratio(-p(6), p(7))
        cost = p(9)+m*(p(10)+m*p(11))
        x = ratio(-p(8), cost)
        slack = pace-n*x*(F(3, 2)+F(2, 5)*m**2)
        even = (1-a-b)*slack+2*strain*a*b-n*x*((F(3, 2)+m)**2*a+(F(3, 2)-m)**2*b)
        odd = (1-a-b)*strain+2*slack+2*n*x*(F(9, 4)-m**2)
        check(all(positive(z) for z in (x, slack, slack**2-a*b*strain**2,
                                        even, even**2-a*b*odd**2)), "moving tests")
    else:
        check(swing.misses() and p(16).misses(), "stationary exclusion")


def bracket(x):
    n = 10**40
    l, r = x.l*n//1, -(-x.r*n//1)
    check(r == l+1, "crosses a decimal")
    return F(l, n), F(r, n)


def show(q):
    n = 10**40
    check((q*n).denominator == 1, "nondecimal bound")
    a, b = divmod(int(q*n), n)
    return f"{a}.{b:040d}"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--lean", help="path to Lean when LEAN_PATH is set")
    args = parser.parse_args()
    hi = F(0)
    want = []
    for kind, q0, t0 in SEEDS:
        x = root(kind, q0, t0)
        hit = certify(kind, x)
        check(hit is not None, ("failed contraction", kind))
        check_room(kind, *hit)
        for i in (0, 1):
            for sign in (-1, 1):
                y = list(x)
                y[i] += sign*5*RADIUS
                check(certify(kind, y) is None, "accepted shifted box")
        lo, up = bracket(hit[0])
        check(hi < lo, "unordered roots")
        hi = up
        prices = [verify(K, 11/q)[0] for q in (lo, up)]
        check(prices == ([16, 18] if kind == "transition" else [18, 18]), "orders at endpoints")
        want.extend((q*100, 41, 59, p) for q, p in zip((lo, up), prices))
        print(f"{kind:12} {show(lo)} < q < {show(up)}  endpoint orders {prices}")
    print("4 contractions, 8 rational endpoint orders, 16 shifted boxes rejected")
    if args.run:
        cmd = ([args.lean] if args.lean else ["lake", "env", "lean"]) + ["--run", "MassOrder.lean"]
        out = subprocess.run(cmd+[str(x) for row in want for x in row[:3]],
                             capture_output=True, text=True)
        check(out.returncode == 0, (out.stderr+out.stdout)[-800:])
        check(out.stdout.splitlines() == [" ".join(map(str, row)) for row in want],
              ("runtime mismatch", out.stdout))
        print("Lean runtime matched all 8 rational endpoint orders")


if __name__ == "__main__":
    main()

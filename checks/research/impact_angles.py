"""Exact checks for the exceptional orientations of a spatial binary.

Run python3 -B checks/research/impact_angles.py from the repository root.
Uses only the Python standard library and impact_jets.py.  No floating point.
These tests check the finite Taylor algebra, independently reevaluate the three
Newton equations and compare the high terms after lower readings have matched.
They do not prove existence or convergence.
"""
from dataclasses import dataclass
from fractions import Fraction as F

import impact_jets as ij


@dataclass(frozen=True)
class Q15:
    """A nonrational element a+b sqrt(15).  Rational results reduce to F."""
    a: F
    b: F

    def __post_init__(self):
        ij.check(isinstance(self.a, F) and isinstance(self.b, F) and self.b, "Q15")

    @staticmethod
    def make(a, b):
        return Q15(a, b) if b else a

    def __add__(self, other):
        if isinstance(other, Q15):
            return Q15.make(self.a + other.a, self.b + other.b)
        return Q15(self.a + other, self.b)

    __radd__ = __add__

    def __neg__(self):
        return Q15(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, Q15):
            return Q15.make(self.a*other.a + 15*self.b*other.b,
                            self.a*other.b + self.b*other.a)
        return Q15.make(self.a*other, self.b*other)

    __rmul__ = __mul__

    def __rtruediv__(self, other):
        return (Q15(self.a, -self.b)*other)/(self.a**2 - 15*self.b**2)

    def __truediv__(self, other):
        return self*(F(1)/other)

    def __pow__(self, n):
        ij.check(isinstance(n, int), "noninteger power")
        if n < 0:
            return (F(1)/self)**(-n)
        if n == 0:
            return F(1)
        w = self**(n//2)
        return w*w*(self if n % 2 else F(1))


def example(M, L, d, y, v, h):
    a, b, c = masses = tuple(map(F, M))
    G, bodies = ij.jacobi(masses, L, d, y, v, h, 18)
    I = ij.physical(masses, G, bodies)
    signal = ij.read(I)
    ij.check(signal == ij.predict(masses, G, d, y, v, h), "lower readings")
    ij.check(all(isinstance(x, (Q15, F)) for x in I), "exact arithmetic")

    R = ij.root(ij.dot(y, y))
    mu, nu = b*c/(b+c), a*(b+c)/(a+b+c)
    energy = mu*h + nu*ij.dot(v, v)/2 - G*a*(b+c)/R
    z, n, m = ij.dot(y, d), ij.dot(v, d), ij.dot(y, v)
    A = G*a*mu
    B = A*(b-c)/(b+c)
    C = B*(b*b+c*c)/(b+c)**2
    D2 = A*3*n**2/(2*R**5)
    D3 = B*((15*z**2-3*R**2)*n/2-3*z*m)/R**7
    D5 = C*(63*z**5-70*R**2*z**3+15*R**4*z)/(8*R**11)
    return I, signal, energy, D3, D2, D5


def compare(M, L, d, w, y, v, u, h, order):
    I, left, e, p, s, b = example(M, L, d, y, v, h)
    J, right, f, q, t, c = example(M, L, w, y, u, h)
    ij.check(e == f and left == right, "different launch energy or lower readings")
    ij.check(I[:order] == J[:order] and I[order] != J[order], ("first difference", order))
    # The order-15 term isolates the moving octupole. At order 16 use
    # the even comparison only after the order-15 contribution vanishes.
    ij.check(I[15]-J[15] == F(2,21)*L**3*(p-q), "order 15 response")
    if order == 16:
        p2 = F(73,75)*L**2*(s-t)
        p5 = F(14,15)*L**5*(b-c)
        ij.check((p2 == 0) != (p5 == 0), "must isolate just one effect")
        ij.check(I[16]-J[16] == F(18,16*13)*(p2+p5), "order 16 response")
    return I[order]-J[order]


def main():
    d = (F(1), F(0), F(0))
    y = (F(0), F(5), F(0))
    z = Q15(F(0), F(1))
    node = (z, F(3), F(1))
    ij.check(5*ij.dot(node, d)**2 == 3*ij.dot(node, node), "nodal")
    ij.check(z*z == 15 and (z+1)*(1-z) == -14 and 15/z == z, "field laws")
    counts = [0, 0, 0]
    for a, b, c in [(1, 2, 4), (3, 4, 5), (36, 77, 85), (5, 4, 2)]:
        for L, h in [(F(2), F(-3,2)), (F(3,4), F(0)), (F(3), F(7,5))]:
            v = (F(3), F(1), F(4))
            p = compare((a,b,c), L, d, d, y, v, (-v[0], v[1], v[2]), h, 15)
            counts[0] += 1
            q = compare((a,b,b), L, d, d, y, v, (v[2], v[1], v[0]), h, 16)
            counts[1] += 1
            vel = (F(0), F(-1), F(3))
            r = compare((a,b,c), L, d, ij.times(-1,d), node, vel, vel, h, 16)
            ij.check(isinstance(r, Q15) and r.a == 0, "irrational odd fifth")
            counts[2] += 1
            if a == 3 and L == 2:
                print("witnesses", "transverse I[15]", p, "equal pair I[16]", q,
                      "node I[16]/sqrt(15)", r.b)
    print("PASS", 2*sum(counts), "formal jets through degree 18,",
          "first difference at 15, 16 (equal pair), 16 (nodal)", *counts)


if __name__ == "__main__":
    main()

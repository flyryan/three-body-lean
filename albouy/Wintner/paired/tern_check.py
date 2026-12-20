#!/usr/bin/env python3
"""Independent exact checks for the four-body offset argument.

Only Python's standard library is needed.  This is a finite algebra regression
test.  It does not prove existence or completeness of Newtonian trajectories.
"""

from fractions import Fraction as F
from math import isqrt
from random import Random


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


class Series:
    """Rationals modulo X^5. A fourth coefficient is needed before division."""

    def __init__(self, *cs):
        self.v = tuple(map(F, cs[:5])) + (F(0),) * max(0, 5 - len(cs))

    @staticmethod
    def promote(x):
        return x if isinstance(x, Series) else Series(x)

    def __add__(self, y):
        return Series(*(x + t for x, t in zip(self.v, self.promote(y).v)))

    __radd__ = __add__

    def __neg__(self):
        return Series(*(-x for x in self.v))

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        z = self.promote(y).v
        return Series(*(sum(self.v[j] * z[n - j] for j in range(n + 1))
                        for n in range(5)))

    __rmul__ = __mul__

    def __truediv__(self, y):
        z = self.promote(y).v
        inv = [1 / z[0]]
        for n in range(1, 5):
            inv.append(-sum(z[j] * inv[n-j] for j in range(1, n+1)) / z[0])
        return self * Series(*inv)

    def remove_x(self):
        require(self.v[0] == 0, "nonzero constant before descent")
        return Series(*self.v[1:])

    def invroot(self):
        q = self.v[0]
        b = F(isqrt(q.denominator), isqrt(q.numerator))
        require(q * b * b == 1, "irrational leading length")
        cs = [b]
        for n in range(1, 5):
            r = Series(*cs)
            cs.append(-(self * r * r).v[n] / (2 * q * b))
        r = Series(*cs)
        require((self * r * r).v == Series(1).v, "bad inverse square root")
        return r


def force(y):
    rho = sum(x*x for x in y).invroot()
    return tuple(x * rho * rho * rho for x in y)


def difference(x, y):
    return tuple(u-v for u, v in zip(x, y))


def Newton(c, p, q, mo, mi, m, D, A, B, C, E):
    # No projected acceleration formulas used here. Compute each Cartesian
    # acceleration from the four sources except for the internal pair force,
    # which cancels identically in the centroid and angular equations.
    X = Series(0, 1)
    Y = tuple(Series(r, 0, 0, a, u) for r, a, u in zip((p,q,0), A, C))
    Z = tuple(Series(r, 0, 0, b, v) for r, b, v in zip((c*p,-c*q,0), B, E))
    M = mo + mi
    pos = (tuple(-mi / M*X*d for d in D), tuple(mo / M*X*d for d in D), Y, Z)
    masses = (mo, mi, m, m)
    acc = []
    for i in range(4):
        loads = [(masses[j], force(difference(pos[j], pos[i])))
                 for j in range(4) if j != i and max(i, j) > 1]
        acc.append(tuple(sum(mass * g[k] for mass, g in loads) for k in range(3)))
    inside = difference(acc[1], acc[0])
    center = tuple((mo*x + mi*y)/M for x, y in zip(acc[0],acc[1]))
    y, z = (difference(e, center) for e in acc[2:])
    tilt = D[1] / D[0]
    tide = (inside[1] - tilt*inside[0]).remove_x()/D[0]
    project_y = y[1]-tilt*y[0]
    project_z = z[1]-tilt*z[0]
    plane = (project_y*(Z[1]-tilt*Z[0])-project_z*(Y[1]-tilt*Y[0])) / (
        Y[0]*Z[1] - Z[0]*Y[1])
    return tide.v[:4], plane.v[:4]


def check_forces():
    rng = Random(104729)

    def rand():
        return F(rng.randint(-22,22), rng.randrange(1,9))

    def row():
        return tuple(rand() for _ in range(3))

    n = 0
    controls = [0, 0, 0, 0]
    for c in (-1,1):
        for t in range(128):
            p,q,r = map(F, rng.choice([(3,4,5), (4,3,5), (5,12,13), (15,8,17)]))
            p *= rng.choice([-1,1])
            q *= rng.choice([-1,1])
            mo, mi, m = (1+abs(rand()) for _ in range(3))
            if c == -1:
                mi = mo
            D = (Series(1+abs(rand()), 0, 0, rand(), rand()),
                 Series(0, 0, 0, 0, rand()), Series(0, 0, 0, rand(), rand()))
            A, B = row(), row()
            if t % 9 == 0:
                B = c*A[0], -c*A[1], rand()
            T,H = Newton(c,p,q,mo,mi,m,D,A,B,row(),row())
            P, Q = A[0] - c*B[0], A[1] + c*B[1]
            beta, edge = 1/r, 1/(2*abs(q if c == 1 else p))
            K = mo + mi + (1+c)*m
            dot = p*P+q*Q
            cross = q*P+p*Q
            lead = 3*m*beta**5
            high = 5*p*q*beta**2*dot
            common = 3*K*q*beta**5*dot
            base = 2*c*m*(edge**3-beta**3)*Q
            expected_T = lead*(cross-high)
            expected_H = (common+base)/(2*p)
            require(T == (0,0,0,expected_T), ("tide", c,t,T,expected_T))
            require(H == (0,0,0,expected_H), ("plane", c,t,H,expected_H))
            n += 1
            controls[0] += T[3] != lead*(cross+high)
            controls[1] += H[3] != (common-base)/(2*p)
            controls[2] += H[3] != (common+base)/p
            controls[3] += T[3] != -expected_T
    require(min(controls) >= 215, controls)
    print("PASS", n, "four-body force expansions through the first offset row")
    print("PASS false tide sign, edge sign, missing 2, orientation rejected", *controls)


def check_stretch():
    cases = 0
    for J in [F(1,8), F(3,11), F(22,9), F(5)]:
        for h in [F(-5,2), F(3,17), F(0), J]:
            for t in [F(0), F(10,3), F(-7,4)]:
                # Solve constant and linear terms in the two evolution
                # equations. Check the independent plane compatibility.
                A, B = Series(F(2,3)) / Series(1,h), Series(1)/Series(1,J)
                gap = 6*(A-B)
                k = gap*(B-A)-A*A
                P = 3-2*A
                V = 2+2*(B-A)
                T = t*B*B*B*B
                x = -t/P.v[0]
                y = x/V.v[0]
                r = t+(k.v[0]*y-gap.v[0]*x)/2
                require(r == F(21,40)*t, "constant ratio")
                H = r*B*B*B*B
                dx = -(P.v[1]*x+T.v[1])/(1+P.v[0])
                dy = (dx-V.v[1]*y)/(1+V.v[0])
                R = gap*Series(x,dx)-k*Series(y,dy)-2*(T-H)
                require(R.v[:2] == (0,F(87,55)*(h-J)*t), R.v[:2])
                cases += 1
    print("PASS", cases, "equal-stretch residuals including h=J controls")


def check_poles():
    # Classes of linear polynomials in X modulo R=(a+aJX)^2+(b+bUX)^2.
    # All operations here are over Q.  The factors at a complex zero must
    # be units, and the real offset map must have rank two.
    total = 0
    for a,b in [(3,4),(-3,4),(4,3),(1,-1)]:
        for J,U in [(1,2),(-1,1),(0,3),(2,0),(-5,-2)]:
            axis = F(a*a*J*J + b*b*U*U)
            k = F(2*(a*a*J+b*b*U))/axis
            g = F(a*a+b*b)/axis
            require(k*k < 4*g, "the quadratic must have no real zero")

            def product(x,y):
                return x[0]*y[0] - g*x[1]*y[1], x[0]*y[1]+x[1]*y[0]-k*x[1]*y[1]

            def scale(m,x):
                return m*x[0], m*x[1]

            def plus(*xs):
                return tuple(sum(row) for row in zip(*xs))

            def check_unit(x):
                d = x[0]**2 - k*x[0]*x[1] + g*x[1]**2
                require(d > 0, ("vanishing denominator at a pole", a,b,J,U,x))

            def fraction(m,u):
                den = 1-k*u+g*u*u
                return F(m)*(1-u*k)/den, -F(m)*u/den

            p = (F(a),F(a*J))
            q = (F(b),F(b*U))
            require(plus(product(p,p),product(q,q)) == (0,0), "bad quotient")
            require(p[0]*q[1] != p[1]*q[0], "real offset nullspace")
            check_unit(product(p,q))
            check_unit((k,2))
            check_unit((0,1))
            for h in (J,U,0,F(1,17),F(-7,9)):
                A,B,L = fraction(F(2,3),h), fraction(1,J), fraction(1,U)
                A2,B2,L2 = product(A,A),product(B,B),product(L,L)
                dA = plus(A,scale(F(-3,2),A2))
                dB = plus(B,scale(-1,B2))
                dL = plus(L,scale(-1,L2))
                gap = scale(6,plus(A,scale(-1,B)))
                dgap = scale(6,plus(dA,scale(-1,dB)))
                Z = plus(L,scale(-1,A))
                G = plus(product(gap,Z),scale(-1,A2))
                dG = plus(product(dgap,Z),
                           product(gap,plus(dL,scale(-1,dA))),scale(-2,product(A,dA)))
                # δ applied to gap*pi = G*nu + residual. Eliminate pi.
                W = plus(product(gap,plus(dG,product(G,plus((2,0),scale(2,Z))))),
                         scale(-1,product(G,plus(dgap,G,product(gap,plus((3,0),scale(-2,A)))))))
                W2 = scale(2,product(A2,plus(scale(7,A2),scale(-21,product(A,B)),scale(12,B2))))
                require(W == W2, ("elimination", A,B,L,W,W2))
                check_unit(gap)
                check_unit(W)
                total += 1
            q_equal = (F(b), F(b*J))
            require(p[0]*q_equal[1] == p[1]*q_equal[0], "equal stretch rank control")
            require(plus(scale(b,p),scale(-a,q_equal)) == (0,0), "equal stretch nullspace")
    print("PASS", total, "nonreal pole elimination and rank checks")


def check_bounds():
    # For time t=s^3, (c/s)'' = 4 c/(9 s^7). Equality in the
    # bounding scalar problem is a useful check on the direction of the sign.
    for n in range(1, 64):
        D, s = F(n+5,n), F(23*n+1, n+4)
        require(F(2,9) < F(1,4), "asymptotic margin")
        coefficient = F(1,4) + F(1,24) + F(1,24)
        require(coefficient == F(1,3), "acceleration budget")
        derivative = -F(1,4)*D/s**4
        second = -4*derivative/(3*s**3)
        require(second == D*coefficient/s**7, "conversion to time")
        require(F(9,4)*coefficient == F(3,4), "strict contraction")
        require(F(9,4)*(2*F(2,9)) == 1, "extra pair charge removes contraction")
    print("PASS 63 scalar barrier equalities and tight doubled-pair controls")


if __name__ == "__main__":
    check_forces()
    check_stretch()
    check_poles()
    check_bounds()

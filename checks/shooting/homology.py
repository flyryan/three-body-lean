"""Normalized harmonic expansion for equal inner masses and a fixed receding third.

Run with only the standard library, or with python-flint for faster fractions.
No floating point arithmetic enters a polynomial or a bound.
"""
import os
import sys
from time import monotonic

if os.environ.get("PURE") != "1":
    try:
        from flint import fmpq as Q
    except ImportError:
        from fractions import Fraction as Q
else:
    from fractions import Fraction as Q

# Exponents of A, B, bar A, bar B, S, K, i. S is a Laurent variable.
ZERO = (0, 0, 0, 0, 0, 0, 0)


def check(test, msg):
    if not test:
        raise ArithmeticError(msg)


class Poly(dict):
    """Sparse complex polynomial with signed S powers, modulo i^2+1."""
    def __init__(self, x=0):
        if isinstance(x, dict):
            super().__init__(x)
        else:
            super().__init__({ZERO: Q(x)} if x else {})

    def inc(self, ex, c):
        if c:
            v = self.get(ex, 0) + c
            if v:
                self[ex] = v
            else:
                del self[ex]

    def __add__(self, q):
        out = Poly(self)
        if isinstance(q, Poly):
            for m, v in q.items():
                out.inc(m, v)
        else:
            out.inc(ZERO, Q(q))
        return out

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.items()})

    def __sub__(self, q):
        return self + (-q)

    def __rsub__(self, q):
        return -self + q

    def __mul__(self, q):
        if not isinstance(q, Poly):
            return Poly({m: c*q for m, c in self.items()}) if q else Poly()
        out = Poly()
        if len(q) < len(self):
            return q*self
        for (a,b,c,d,e,k,i), v in self.items():
            for (x,y,z,w,s,h,j), u in q.items():
                m = a+x, b+y, c+z, d+w, e+s, k+h, i^j
                out.inc(m, -(v*u) if i & j else v*u)
        return out

    __rmul__ = __mul__

    def __truediv__(self, n):
        return self * (Q(1)/n)

    def __pow__(self, n):
        check(n >= 0, "only polynomial powers")
        if n == 0:
            return Poly(1)
        if n == 1:
            return self
        half = self**(n//2)
        return half*half if n%2 == 0 else half*half*self

    def diff(self, j):
        out = Poly()
        for m, v in self.items():
            n = m[j]
            if n:
                out[m[:j]+(n-1,)+m[j+1:]] = n*v
        return out

    def conj(self):
        return Poly({(c,d,a,b,e,k,i): (-v if i else v)
                     for (a,b,c,d,e,k,i), v in self.items()})

    def complex_real(self):
        return (self + self.conj()) / 2

    def complex_imag(self):
        return (self.conj() - self) * I / 2

    def mean(self):
        return Poly({m: v for m,v in self.items() if frequency(m) == 0})

    def solve(self):
        """Return the zero-mean solution of D_0 P = -self."""
        check(not self.mean(), "nonzero average in homological equation")
        return Poly({m: v / frequency(m) for m,v in self.items()}) * I


def coord(j, n=1):
    return Poly({ZERO[:j]+(n,)+ZERO[j+1:]: Q(1)})


def frequency(m):
    return m[1]+m[2]-m[0]-m[3]


A, B, C, D, S, K, I = map(coord, range(7))
invS = coord(4, -1)
u, v = (A+B)/2, (B-A)*I/2
rho = u*u.conj()
avg = (A*C+B*D)/4
theta = K - (u.conj()*v).complex_imag()*Q(3,2)
check(rho.mean() == avg, "oscillator average")
check(theta == K + (A*C-B*D)*Q(3,8), "angular momentum identity")


def fields(N):
    """Return the exact polynomial coefficients of F, G_radial, chi and torque."""
    f, g, chi, torque = [[Poly() for _ in range(N+1)] for _ in range(4)]
    c = [Q(1)]
    for k in range(1,N):
        c.append(c[-1] * Q(2*k-1, 2*k))
    power = [(u*u/2)**i for i in range(N)]
    for m in range(2,N+1):
        n = m-2
        z = sum((power[i]*power[n-i].conj() * (c[i]*c[n-i]*(2*(n-i)+1))
                 for i in range(n+1)), Poly())
        if n % 2:
            f[m] = 2*z
            chi[m] = ((u*v).conj()*f[m]).complex_real()/2
            torque[m] = rho*((u*u).conj()*f[m]).complex_imag()
        else:
            g[m] = -3*z.complex_real()
    return f,g,chi,torque


def actions(j, p):
    """Operators multiplying the non-oscillatory, spin and tidal field factors."""
    a,b,c,d,s,k = (p.diff(i) for i in range(6))
    # dA/dtheta=-iA-chi*u+i*rho*ubar*F/2-i*psi_dot*A/2. B has the opposite F.
    scale = p*(1+2*j)+S*s-K*k-u*(a+b)-u.conj()*(c+d)
    force = rho*u.conj()*I*(a-b)/2
    phase = (C*c+D*d-A*a-B*b)*rho*theta*I/2
    return -j*rho*S*p, rho*s, scale, force, phase


def generate(N, verbose=False):
    """Cancel all powers through N by solving one average and one oscillatory part."""
    check(N >= 3, "order at least three")
    start = monotonic()
    f,g,chi,torque = fields(N)
    coeff = [Poly() for _ in range(N+1)]
    # contributions whose source has already had its average determined
    pending = torque.copy()
    for n in range(3, N+1):
        j = n-1
        raw = pending[n] - j*rho*S*coeff[j]
        constant = raw.mean()
        coeff[j] += 2*constant*invS/j
        # use A*C+B*D=2 only for this cancellation of the constant mode
        coeff[n] = (raw-constant-2*(rho-avg)*constant).solve()
        check(coeff[j].conj() == coeff[j] and coeff[n].conj() == coeff[n], "reality")
        if verbose:
            print("order", n, "previous",len(coeff[j]),"osc",len(coeff[n]),
                  "seconds",round(monotonic()-start,3), file=sys.stderr, flush=True)
        if n == N:
            break
        _, ds, scale, tide, phase = actions(j, coeff[j])
        for z in range(2, N-j+1):
            b = j+z
            if z == 2:
                pending[b] += phase
            if z == 3:
                pending[b] += ds*theta**2
            if z%2 == 0:
                pending[b] += ds*g[z]
            else:
                impulse = tide*f[z]
                pending[b] += scale*chi[z]+impulse+impulse.conj()
    return coeff


if __name__ == "__main__":
    terms = generate(int(sys.argv[1]) if len(sys.argv)>1 else 6, True)
    print("polynomial size", sum(map(len,terms)))

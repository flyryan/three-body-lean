"""Rational tangent checks of the proposed clock near a binary.

Use Newton's three particle accelerations as the derivatives of the three
velocities. Differentiate the coordinate formulas independently by the
product rule. This checks identities at ordinary states, not trajectories.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import permutations
from math import isqrt


@dataclass(frozen=True)
class Pair:
    value: Q
    slope: Q = Q(0)

    def __add__(self, b):
        b = lift(b)
        return Pair(self.value+b.value, self.slope+b.slope)

    __radd__ = __add__

    def __neg__(self):
        return Pair(-self.value, -self.slope)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        b = lift(b)
        return Pair(self.value*b.value, self.value*b.slope+self.slope*b.value)

    __rmul__ = __mul__

    def __pow__(self, n):
        return Pair(self.value**n, n*self.value**(n-1)*self.slope)

    def __truediv__(self, b):
        return self * lift(b)**-1

    def __rtruediv__(self, b):
        return b * (self**-1)


def lift(x):
    return x if isinstance(x, Pair) else Pair(Q(x))


def add(*xx):
    return tuple(map(sum, zip(*xx, strict=True)))


def scale(c, x):
    return tuple(c*i for i in x)


def sub(x, y):
    return add(x, scale(-1, y))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def norm(x):
    u = lift(dot(x, x))
    r = Q(isqrt(u.value.numerator), isqrt(u.value.denominator))
    assert r*r == u.value > 0
    return Pair(r, u.slope/(2*r))


def bind(x, v):
    return tuple(Pair(Q(i),Q(j)) for i,j in zip(x,v,strict=True))


def accel(p, m, g):
    def term(i, j):
        x = sub(p[j], p[i])
        return scale(g*m[j]/norm(x).value**3, x)
    return tuple(add(*(term(i,j) for j in range(3) if i!=j)) for i in range(3))


def xyz(P, b, c):
    A, B, C = P
    return sub(C, B), sub(A, scale(1/(b+c), add(scale(b, B), scale(c, C))))


def probe(q, vel, mass, g):
    m = tuple(map(Q, mass))
    g = Q(g)
    a,b,c = m
    z = b+c
    T = a+z
    k = g*z
    mu,nu = b*c/z,a*z/T
    alpha,beta = b/z,c/z
    Q0 = tuple(bind(x,v) for x,v in zip(q,vel,strict=True))
    V0 = tuple(bind(v,a) for v,a in zip(vel,accel(q,m,g),strict=True))
    x,y = xyz(Q0,b,c)
    v,w = xyz(V0,b,c)
    r = norm(x)
    p = scale(r,v)
    H = dot(x,v)
    L = sub(scale(dot(v,v)-k/r,x), scale(H,v))
    R,S = sub(Q0[0],Q0[1]),sub(Q0[0],Q0[2])
    u,t = 1/norm(R),1/norm(S)
    F = scale(g*a,sub(scale(t**3,S),scale(u**3,R)))
    Z = scale(-g*T,add(scale(alpha*u**3,R),scale(beta*t**3,S)))
    U = g*a*(b*u+c*t)

    I,J,E = Pair(Q(0)),Pair(Q(0)),Pair(Q(0))
    for i,j in ((0,1),(1,2),(2,0)):
        X,V = sub(Q0[j],Q0[i]),sub(V0[j],V0[i])
        m0 = m[i]*m[j]
        I += m0/T * dot(X,X)
        J += m0/T * dot(X,V)
        E += m0 * (dot(V,V)/(2*T) - g/norm(X))
    assert I.slope == 2*J.value and E.slope == 0
    assert I == mu*r*r + nu*dot(y,y)
    assert J == mu*H + nu*dot(y,w)
    h = (E+U - nu*dot(w,w)/2)/mu
    assert h == dot(v,v)/2-k/r
    b0 = 4096
    assert b0 + 2*E.value>0
    speed = J.slope + b0
    lam = 1/(g*b*c + r*(b0+2*E+U))
    d = r*lam
    assert speed > 0 and d.value*speed == 1
    assert dot(x,F)*mu+dot(y,Z)*nu == -U

    def check(a,b):
        assert a.slope*d.value == b.value

    def vector(a,b):
        for i,j in zip(a,b,strict=True):
            check(i,j)

    vector(x,scale(lam,p))
    vector(y,scale(d,w))
    vector(w,scale(d,Z))
    check(r,lam*H)
    B = k+r*(2*h+dot(x,F))
    check(H,lam*B)
    # Physical time throughout these three identities. Clear denominators
    # to keep a state with zero radial rate in the test.
    assert (H**2).slope == 2*B.value*r.slope
    assert r.value*(H**3).slope == 3*H.value**2*B.value
    assert H**6 == (H**2/r)**3 * r**3
    vector(p,scale(lam,add(scale(2*h,x),scale(-1,L),scale(r*r,F))))
    vector(L,scale(lam,add(scale(2*dot(p,F),x),scale(-dot(x,F),p),scale(-r*H,F))))
    # Use an extra vector instead of eccentricity. Verify its physical
    # derivative and the acceleration directly from the three bodies.
    Bv = sub(scale(H,v),scale(k/r,x))
    assert Bv == sub(scale(2*h,x),L)
    assert sub(scale(H,p),scale(r,Bv)) == scale(k,x)
    check(h,lam*dot(p,F))
    vector(Bv,scale(lam,add(scale(2*h+dot(x,F),p),scale(r*H,F))))
    vector(p,scale(lam,add(Bv,scale(r*r,F))))
    assert dot(Bv,Bv)==k*k+2*h*H*H
    assert dot(p,Bv)==H*(2*h*r+k)
    assert dot(x,Bv)==H*H-k*r
    transverse = sub(Bv,scale(k/r,x))
    assert dot(transverse,transverse) == 2*h*H**2-2*k*H**2/r+4*k*k
    du = -u**3*dot(R,add(scale(d,w),scale(beta*lam,p)))
    dt = -t**3*dot(S,sub(scale(d,w),scale(alpha*lam,p)))
    check(u,du)
    check(t,dt)
    check(lam,-lam**2*((b0+2*E+U)*lam*H+r*g*a*(b*du+c*dt)))
    assert all(type(z.value) is Q and type(z.slope) is Q for z in (*p,*L,H,lam))
    return E.value, tuple(i.value for i in L)


def run():
    count,signs = 0,set()
    for points in (((0,0,0),(3,0,0),(3,4,0)),
                   ((0,0,0),(2,0,0),(9,0,0)),
                   ((-3,0,0),(3,0,0),(0,4,0))):
        for q in permutations(points):
            for v in (((0,0,0),)*3,((1,2,-5),(-1,3,2),(2,5,2)),
                      ((0,2,0),(0,-1,3),(-4,0,-3))):
                for m in ((1,1,1),(2,3,7),(Q(4,3),Q(8,13),Q(1,7))):
                    for g in [1,Q(9,5)]:
                        energy,_ = probe(q,v,m,g)
                        signs.add((energy>0)-(energy<0))
                        count+=1
    assert count==324 and signs=={-1,1}
    q=((0,0,0),(3,0,0),(3,4,0))
    v=((1,2,3),(0,0,0),(0,0,0))
    g=Q(14,3)/(Q(1,3)+Q(1,4)+Q(1,5))
    e,_=probe(q,v,(1,1,1),g)
    assert e==0
    print(count+1,'ordinary states, including positive, negative and zero energy, common drift 4096')
    # Families of ordinary snapshots, not presented as a single integral curve.
    # k=2, e_inner=0. The same direction and limiting energy on each.
    for sign in (-1,1):
        for i in (1,2,3,10,60):
            z=Q(sign,10**i)
            q=((2,0,0),(-z*z/2,0,0),(z*z/2,0,0))
            v=Q(1)/z
            e,radial=probe(q,((0,0,0),(-v,0,0),(v,0,0)),(1,1,1),1)
            f,tangent=probe(q,((0,0,0),(0,-v,0),(0,v,0)),(1,1,1),1)
            assert e==f and radial==(-2,0,0) and tangent==(2,0,0)
    print('10 radial and 10 tangential near-contact controls')

if __name__=='__main__':
    assert __debug__
    run()

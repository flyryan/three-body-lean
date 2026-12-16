"""Exact formal-series cross-check of the spatial impact readings.

Use only the Python standard library.  The series are finite algebraic tests.
Existence, convergence and reconstruction are separate Lean results.  The
solver uses relative coordinates.  The checks below recompute all individual
body accelerations and form the readings from barycentric inertia alone.
Every coefficient is a rational number.  There is no integration or fitting.

The auxiliary real variable z satisfies t = z**3.  Put x=C-B = z**2 U,
Y=A-(b B+c C)/(b+c) and U(0)=L d.  Then

 z² U'' + 2 z U' - 2 U + 9 G(b+c) U/|U|³ = 9 z⁴ f_tide
 z² Y'' - 2 z Y' = 9 z⁶ g_outer.

This form resolves the resonance at order two in U using the chosen inner
energy.  It is independent of the integration and divided differences used
in the proofs.  A zero coefficient in this script means exact cancellation.
"""
from fractions import Fraction as F
from math import isqrt
from functools import reduce
import operator

ZERO = (F(0),)*3

def check(condition, message):
    if not condition:
        raise ArithmeticError(message)

def root(x):
    x = F(x)
    r = F(isqrt(x.numerator), isqrt(x.denominator))
    check(r*r == x and r > 0, ("positive rational root", x))
    return r

def times(c, x):
    return tuple(c*t for t in x)

def add(*xs):
    return tuple(map(sum, zip(*xs)))

def sub(x, y):
    return add(x, times(-1, y))

def dot(x, y):
    return sum(a*b for a,b in zip(x,y))

def cross(x, y):
    u,v,w = x
    r,s,t = y
    return (v*t-w*s,w*r-u*t,u*s-v*r)

def convolve(x, y, op, n):
    return reduce(operator.add, (op(x[i],y[n-i]) for i in range(n+1)))

def product(x, y):
    return [convolve(x,y,operator.mul,n) for n in range(min(len(x),len(y)))]

def squared(X):
    return [convolve(X,X,dot,n) for n in range(len(X))]

def powseries(a, p):
    # a f' = p f a' with p a half integer.
    y = [root(a[0])**int(2*p)]
    for n in range(1,len(a)):
        y.append(sum(((p+1)*i-n)*a[i]*y[n-i] for i in range(1,n+1))/(n*a[0]))
    return y

def pull_n(X, n):
    a = powseries(squared(X[:n+1]), F(-3,2))
    return add(*(times(a[i],X[n-i]) for i in range(n+1)))

def gravity(x):
    # Independent force calculation.  The inverse distance comes first
    # from imposing A f² = 1, then the inverse cube by convolution.
    a = squared(x)
    f = [1/root(a[0])]
    for n in range(1,len(a)):
        f.append(F(0))
        q = product(f,f)
        f[n] = -convolve(a,q,operator.mul,n)/(2*a[0]*f[0])
    p = product(f,product(f,f))
    return [add(*(times(p[i],x[n-i]) for i in range(n+1))) for n in range(len(a))]

def jacobi(masses, L, d, y, v, h, N):
    a,b,c = masses
    G = 2*L**3/(9*(b+c))
    check(dot(d,d) == 1, "unit contact direction")
    alpha,beta = b/(b+c),c/(b+c)
    U,Y = [times(L,d)]+[ZERO]*N,[y]+[ZERO]*N
    for n in range(1,N+1):
        x = [ZERO,ZERO]+U
        def force(j, w):
            return pull_n([add(Y[i],times(w,x[i])) for i in range(j+1)],j)
        rhs = times(-9*G*(b+c),pull_n(U,n))
        if n >= 4:
            rhs = add(rhs, times(9*G*a, sub(force(n-4,-alpha),force(n-4,beta))))
        # Matrix n(n+1) I - 6 d d^T is diagonal on d and its orthogonal plane.
        along = dot(rhs,d)
        divisor = n*(n+1)
        if n == 2:
            check(along == 0, "compatibility at the free energy")
            axial = 9*h/(10*L)
        else:
            axial = along/(divisor-6)
        U[n] = add(times(axial,d),times(F(1,divisor),sub(rhs,times(along,d))))
        if n == 3:
            Y[n] = v
        if n >= 6:
            Y[n] = times(-9*G*(a+b+c)/(n*(n-3)),add(
                times(alpha,force(n-6,beta)),times(beta,force(n-6,-alpha))))
    x = ([ZERO,ZERO]+U)[:N+1]
    A = [times((b+c)/(a+b+c),w) for w in Y]
    K = [times(-a/(a+b+c),w) for w in Y]
    B = [sub(q,times(beta,w)) for q,w in zip(K,x)]
    C = [add(q,times(alpha,w)) for q,w in zip(K,x)]
    return G, (A,B,C)

def physical(masses, G, bodies):
    N = len(bodies[0])-1
    f = [[ZERO]*(N+1) for _ in range(3)]
    for i,j,shift in ((0,1,6),(0,2,6),(1,2,2)):
        gap = list(map(sub,bodies[j],bodies[i]))
        coeff = gravity(gap[2:] if shift==2 else gap)
        for n in range(shift,N+1):
            val = times(9*G,coeff[n-shift])
            f[i][n] = add(f[i][n],times(masses[j],val))
            f[j][n] = sub(f[j][n],times(masses[i],val))
    for n in range(N+1):
        check(add(*(times(m,b[n]) for m,b in zip(masses,bodies))) == ZERO, ("center",n))
        for i,body in enumerate(bodies):
            check(times(n*(n-3),body[n]) == f[i][n], ("Newton",i,n))
        if n != 3:
            J = add(*(times(m*i,cross(q[n-i],q[i])) for q,m in zip(bodies,masses)
                      for i in range(1,n+1))) if n else ZERO
            check(J == ZERO, ("angular momentum",n))
    return [sum(m*u for m,u in zip(masses,coeff)) for coeff in zip(*map(squared,bodies))]

def read(I):
    # t=z³.  T=z² I''(t)/2 remains regular.  p[4] is z^4 times the
    # finite signal from which delta, gamma and the tidal term are read.
    check(I[1:3] == [0,0], "centered inertia is differentiable")
    T = [F(n*(n-3),18)*I[n] for n in range(4,len(I))]
    check(T[1] == 0 and T[0] > 0, "residue")
    eta,beta = T[0]**3,T[2]
    Y = T[:]
    Y[2] -= beta
    def centered(y):
        yy = product(y,y)
        c = [u/eta for u in product(yy,y)]
        c[0] -= 1
        return product(c,yy)
    p = centered(Y)
    check(not any(p[:4]), "unexpected polynomial before fourth order")
    delta,gamma = p[4],p[5]/(3*Y[0])
    p[4] -= delta
    for n in range(5,len(p)):
        p[n] -= 3*gamma*Y[n-5]
    Z = product(p,Y)[6]
    Y[5] -= gamma
    p = centered(Y)
    p[4] -= delta
    p = product(p,Y)
    p[6] -= Z
    q = product(p,Y)
    check(not any(q[:8]), "unexpected signal before cubic skew")
    return (I[0], I[3]/2, eta, beta, delta, gamma, Z, q[8], q[9]/Y[0])

def predict(masses, G, d, y, v, h):
    a,b,c = masses
    mu,nu = b*c/(b+c),a*(b+c)/(a+b+c)
    K, k, g = G*b*c,G*(b+c),G*(a+b+c)
    r = root(dot(y,y))
    W = nu*g/r
    H = mu*h
    E = H+nu*dot(v,v)/2-W
    u,j,w = dot(y,d),dot(y,v),dot(v,d)
    eta = 2*K**3/(9*k)
    T = G*a/r**3*(3*u*u/r**2-1)
    skew = G*a*(b-c)/(b+c)*(5*u**3/r**7-3*u/r**5)/2
    C = nu*(g*g/r**4+g*(3*j*j/r**5-dot(v,v)/r**3))
    B = 3*eta*C/2+3141*H**4/67375+162*eta*H*T/55+135*eta*K*skew/11
    rate = G*a*(6*u*w/r**5+(3/r**5-15*u*u/r**7)*j)
    return (nu*r*r,nu*j,eta,2*E+W-H/5,6*H**2/35,-W*j/r**2,
            6*eta*T-4*H**3/75,B,45*eta*rate/7)

def run(masses, L, d, y, v, h, N=14):
    masses = tuple(map(F,masses))
    d,y,v = (tuple(map(F,w)) for w in (d,y,v))
    G, bodies = jacobi(masses,F(L),d,y,v,F(h),N)
    I = physical(masses,G,bodies)
    actual = read(I)
    expected = predict(masses,G,d,y,v,F(h))
    for n,(p,q) in enumerate(zip(actual,expected),1):
        check(isinstance(p,F) and isinstance(q,F),"nonrational reading")
        check(p == q, ("reading",n,p,q,masses,L,d,y,v,h))
    return actual, I

def main():
    examples = 0
    controls = 0
    roots = ((1,1,1),(1,2,4),(2,4,1),(7,5,5),(3,4,5),(36,77,85))
    for a,b,c in roots:
        for L,h in ((3,-2),(F(3,2),0),(2,F(19,7))):
            for y,v in (((5,0,0),(2,0,0)),((0,3,4),(1,2,3)),
                        ((3,4,0),(7,-1,6)),((1,2,2),(0,0,0))):
                d = (1,0,0)
                pos,I = run((a,b,c),L,d,y,v,h)
                neg,J = run((a,b,c),L,(-1,0,0),y,v,h)
                check(pos[:7]==neg[:7], "first seven must ignore reversal")
                examples += 2
                if b!=c and y[0] != 0:
                    check(pos[7]!=neg[7] and I[:12]==J[:12] and I[12]!=J[12],
                          "eighth must distinguish this reversal")
                    controls += 1
                else:
                    check(pos[7]==neg[7], "skew must vanish")
    pos,I = run((1,2,4),3,(1,0,0),(3,4,0),(0,5,0),-2)
    neg,J = run((1,2,4),3,(1,0,0),(3,4,0),(F(24,5),F(7,5),0),-2)
    check(pos[:8]==neg[:8] and pos[8]!=neg[8] and I[:13]==J[:13] and I[13]!=J[13],
          "ninth must distinguish the tangent directions")
    # A non-axial, genuinely spatial example.  Reverse time, rescale
    # masses and space, then intentionally corrupt the input readings.
    d = (F(2,3),F(-2,3),F(1,3))
    y,v = (2,3,6),(-1,5,-9)
    check(dot(cross(d,y),v) != 0, "three-dimensional span")
    z,J = run((3,4,5),4,d,y,v,-3)
    r = F(7,5)
    zs,K = run(times(r*r,(3,4,5)),4/r,d,times(1/r,y),times(1/r,v),-3/r**2)
    check(J == K and z == zs, "change of gravity preserving all readings")
    zr,K = run((3,4,5),4,d,y,times(-1,v),-3)
    check(all(a == b*(-1)**n for n,(a,b) in enumerate(zip(J,K))), "time reversal")
    check(all(a == (-b if i in (1,5,8) else b) for i,(a,b) in enumerate(zip(z,zr))),
          "orient the three time-odd readings")
    for n,i in ((12,7),(13,8)):
        for s in (-1,1):
            damaged = J[:]
            damaged[n] += F(s,2**120)
            zz = read(damaged)
            check(zz[:i] == z[:i] and zz[i] != z[i], ("damage went undetected",n))
    examples += 3
    print("exact rational impact jets", examples+2, "through degree", len(I)-1)
    print("separated by the eighth reading", controls, "reversed pairs")
    print("separated by the ninth reading", str(pos[8]),str(neg[8]))
    print("scale, reversal and four damaged higher-coefficient controls passed")

if __name__ == "__main__":
    main()

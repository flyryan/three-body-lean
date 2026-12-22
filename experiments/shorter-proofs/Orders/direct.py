"""Exact checks of the four thresholds directly from Newton's particle sums.

Only the standard Python library is used. q_n denotes the coefficient, not
the nth derivative. The coupling is G = g b^(3/2), so g(b/r^2)^(3/2) is
rational at each chosen side. All subsequent computations are rational.
"""
from fractions import Fraction as F
from math import isqrt
from itertools import permutations
from collections import Counter

def add(*u):
    return tuple(sum(xs) for xs in zip(*u, strict=True))

def mul(a, x):
    return tuple(a*t for t in x)

def sub(x, y):
    return add(x, mul(-1, y))

def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))

def cross(a, b):
    return tuple(a[i]*b[j]-b[i]*a[j] for i, j in [(1,2),(2,0),(0,1)])

def square(a):
    return dot(a,a)

def root(x):
    r=F(isqrt(x.numerator),isqrt(x.denominator))
    assert r > 0 and r*r == x
    return r

pairs=((0,1,2),(1,2,0),(2,0,1))
def edges(p):
    return tuple(sub(p[j],p[i]) for i,j,_ in pairs)

def readings(p,v):
    return tuple(dot(x,u) for x,u in zip(edges(p),edges(v),strict=True))

def skew(p,v):
    x,y,_=edges(p)
    u,w,_=edges(v)
    return dot(x,w)-dot(y,u)

def solve(A,b):
    """Solve three projected readings, independently of the closed formulas."""
    m=[list(map(F,r)) + [F(t)] for r,t in zip(A,b,strict=True)]
    for j in range(3):
        s=next(k for k in range(j,3) if m[k][j])
        m[j],m[s]=m[s],m[j]
        m[j]=list(mul(1/m[j][j],m[j]))
        for k in range(3):
            if k!=j:
                m[k]=list(sub(m[k],mul(m[k][j],m[j])))
    ans=tuple(r[-1] for r in m)
    assert tuple(dot(r,ans) for r in A)==tuple(b)
    return ans

def multiply(a,b,n):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(n+1)]

def coefficients(p,v,m,b,g):
    q=[p,v]
    w=[[] for _ in range(3)]
    for n in range(4):
        acc=[(F(0),)*3 for _ in range(3)]
        for k,(i,j,_) in enumerate(pairs):
            y=[sub(x[j],x[i]) for x in q[:n+1]]
            t=[sum(dot(y[u],y[l-u]) for u in range(l+1)) for l in range(n+1)]
            a=w[k]
            if n==0:
                a.append(g*root(F(b,t[0]))**3)
            else:
                # From 2t a' + 3t' a = 0, where t is squared distance.
                a.append(-sum((2*n+l)*t[l]*a[n-l] for l in range(1,n+1))/(2*n*t[0]))
            if n==3:
                assert multiply(multiply(a,a,n),multiply(t,multiply(t,t,n),n),n)==[g*g*b**3,0,0,0]
            force=add(*(mul(a[u],y[n-u]) for u in range(n+1)))
            acc[i]=add(acc[i],mul(m[j],force))
            acc[j]=add(acc[j],mul(-m[i],force))
        assert not any(add(*(mul(u,x) for u,x in zip(m,acc,strict=True))))
        q.append(tuple(mul(F(1,(n+2)*(n+1)),x) for x in acc))
    es=[edges(x) for x in q]
    table=[tuple(sum(dot(es[i][k],es[n-i][k]) for i in range(n+1))
                 for k in range(3)) for n in range(6)]
    return table,w

def geometry(p,r,normal=True):
    x,y,z=edges(p)
    N=cross(x,y)
    d=square(N)
    ax=solve((x,y,N),(1,1,d if normal else 0))
    A,B,C=map(square,(x,y,z))
    q,l,k=solve(((A,1,0),(B,0,1),(C,2,2)),r)
    assert 2*A+2*B-C==square(sub(x,y))>0
    assert q==(2*r[0]+2*r[1]-r[2])/(2*A+2*B-C)
    assert not normal or ax==add(N,mul((B-dot(x,y))/d,x),mul((A-dot(x,y))/d,y))
    out=[]
    for sense in [1,-1]:
        # An equivalent particle construction with arbitrary translations.
        u=(F(2),F(0),F(-7,3)*sense)
        out.append(tuple(add(u,mul(q,Y),mul(a,ax),mul(sense,cross(ax,Y)))
                         for Y,a in zip(p,(0,l,l+k),strict=True)))
    return out

def line(p,r):
    x,y,z=edges(p)
    t=dot(x,y)/square(x)
    assert y==mul(t,x) and t*r[2]==(1+t)*(t*r[0]+r[1])
    assert t*(r[2]+1)!=(1+t)*(t*r[0]+r[1])
    u=mul(r[0]/square(x),x)
    w=mul(r[1]/square(y),y)
    o=next(cross(x,e) for e in basis if any(cross(x,e)))
    zero=(F(0),)*3
    return (zero,u,add(u,w)),(zero,add(u,o),add(u,o,w))

def test(p,r,m,b,g,order):
    v,vv=(line if order==2 else geometry)(p,r)
    assert readings(p,v)==readings(p,vv)==r
    lhs,w=coefficients(p,v,m,b,g)
    rhs,_=coefficients(p,vv,m,b,g)
    assert lhs[1]==mul(2,r)
    assert next(n for n in range(6) if lhs[n]!=rhs[n])==order
    if order==2:
        return
    x,y,z=edges(p)
    e=skew(p,v)-skew(p,vv)
    assert e==-4*square(cross(x,y))!=0
    k=order-3
    gap=tuple(-2*m[j]*(w[(i+1)%3][k]-w[(i+2)%3][k])*e/
              (order*(order-1)*(order-2)) for i,(_,_,j) in enumerate(pairs))
    assert sub(lhs[order],rhs[order])==gap
    # Deleting the normal component leaves equal skew, so separation fails.
    u,uu=geometry(p,r,False)
    assert readings(p,u)==readings(p,uu)==r and skew(p,u)==skew(p,uu)
    assert coefficients(p,u,m,b,g)[0]==coefficients(p,uu,m,b,g)[0]

basis=((1,0,0),(0,1,0),(0,0,1))
def example():
    p=tuple(tuple(map(F,x)) for x in basis)
    v=tuple(cross((0,1,2),u) for u in p)
    assert readings(p,v)==(0,0,0) and tuple(map(square,edges(v)))==(9,9,6)
    assert skew(p,v)==-6
    for c in (1,2,3,7):
        m=(F(1),F(2),F(c))
        a=coefficients(p,v,m,2,F(1))[0]
        b=coefficients(p,tuple(mul(-1,x) for x in v),m,2,F(1))[0]
        assert a[:5]==b[:5]
        # G = 2 sqrt(2). Divide by 2 sqrt(2) to recover the length.
        # The fifth derivative of the length difference, divided by G, is
        # 5! times the difference of the fifth coefficients of S, divided by 8.
        assert mul(F(120,8),sub(a[5],b[5]))==(F(-27*c,2),F(27,2),0)
    print('Fifth derivative of AB/G in the example, difference = -27 m_C/2.')

def run():
    example()
    controls=Counter()
    cases=[(2,1,((0,0,0),(2,0,0),(7,0,0))),
           (3,1,((0,0,0),(3,0,0),(3,4,0))),
           (3,1,((-3,0,0),(3,0,0),(0,4,0))),
           (4,2,basis)]
    for n,b,start in cases:
        for perm in permutations(range(3)):
            for j,m in enumerate([(1,1,1),(2,3,5),(F(1,7),F(4,3),2)]):
                def orient(v):
                    x,y,z=v
                    r=((x,y,z),(z,-x,y),((3*x+4*y)*F(1,5),(3*y-4*x)*F(1,5),z))[j]
                    return add(mul([F(1),F(3,2),F(1,2)][j],r),(F(2),F(4,3),F(-1)))
                p=tuple(orient(start[i]) for i in perm)
                for a in ((0,0,0),(2,2,2),(F(-2,7),)*3,(0,1,-2),(1,1,0),(F(1,3),0,F(2,9))):
                    r=tuple(map(F,a))
                    if n==2:
                        x,y,_=edges(p)
                        t=dot(x,y)/square(x)
                        r=r[0],r[1],(1+t)*(r[0]+r[1]/t)
                    actual=n+(n==4 and len(set(r))==1)
                    test(p,r,m,b,[F(1),F(2,3),F(5,13)][j],actual)
                    controls[actual]+=1
    assert controls=={2:108,3:216,4:54,5:54}
    print('Exact Cartesian tests by first differing order:',dict(sorted(controls.items())))
    print('Controls: 108 inconsistent collinear changes and 324 missing normal components.')

if __name__=='__main__':
    assert __debug__
    run()

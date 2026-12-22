"""Exact controls for the change of circulation, in particle coordinates.

Use an equilateral triangle in the plane perpendicular to (1,1,1).
The tests use squared distances. Newton's force is multiplied by the
common cubed side length before comparison. No numerical integration.
Run with Python 3 without -O.
"""
from fractions import Fraction as R
from itertools import permutations, product
from collections import Counter

axes = (0, 1, 2)
origin = (0, 0, 0)
unit = ((1,0,0), (0,1,0), (0,0,1))
def act(a, x):
    return tuple(act(a,v) for v in x) if isinstance(x, tuple) else a*x
def add(x,y):
    return tuple(add(u,v) for u,v in zip(x,y)) if isinstance(x,tuple) else x+y
def sub(x,y):
    return add(x,act(-1,y))
def lift(x):
    return (x,x,x)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def cross(x,y):
    return tuple(x[j]*y[k]-x[k]*y[j] for j,k in ((1,2),(2,0),(0,1)))
def weighted(m, q):
    return tuple(sum(m[i]*q[i][j] for i in axes) for j in axes)
def centre(m,q):
    return act(R(1,sum(m)),weighted(m,q))
def moment(m,q,v):
    return sub(weighted(m,tuple(cross(x,w) for x,w in zip(q,v))),
               act(sum(m),cross(centre(m,q),centre(m,v))))
def edges(q):
    return tuple(sub(q[(i+1)%3],q[i]) for i in axes)
def lengths(q):
    return tuple(dot(a,a) for a in edges(q))
def skew(q,v):
    a,b,_=edges(q)
    u,w,_=edges(v)
    return dot(a,w)-dot(u,b)
def force(m,q):
    r=lengths(q)
    assert r[0]>0 and len(set(r))==1
    # Direct summation. All denominators have been cleared together.
    return tuple(weighted(m,sub(q,lift(q[i]))) for i in axes)
def project(m,p,v):
    a=edges(p)[0]
    u=edges(v)[0]
    w=sub(act(2*R(dot(a,u),dot(a,a)),p),v)
    drift=centre(m,sub(w,v))
    increment=sub(sub(w,v),lift(drift))
    def coefficient(q): return R(skew(p,q),skew(p,v))
    def transform(q): return add(q,act(coefficient(q),increment))
    return w,drift,coefficient,transform

def check():
    if not __debug__:raise RuntimeError('Use Python without optimization.')
    seen=Counter()
    for m,labels,factor,sign in product(
            [(1,1,1),(2,3,5),(1,4,4),(31,2,1)],permutations(axes),[1,3],[-1,1]):
        # A common displacement and a velocity boost test the centre terms.
        offset=lift((7,-2,3))
        p=add(act(factor,tuple(unit[i] for i in labels)),offset)
        radial,rate=R(2,3),R(sign*3,5)
        angular=tuple(cross((1,1,1),u) for u in p)
        v=add(add(act(radial,p),act(rate,angular)),lift((-11,4,2)))
        w,drift,beta,T=project(m,p,v)
        assert skew(p,v)!=0 and skew(p,w)==-skew(p,v)
        assert moment(m,p,w)==act(-1,moment(m,p,v))!=origin
        assert lengths(w)==lengths(v)
        assert beta(p)==0 and beta(v)==1 and beta(w)==-1
        assert T(p)==p and add(T(v),lift(drift))==w
        assert T(lift((1,2,-1)))==lift((1,2,-1))
        # Collinear expansion of the velocity field makes skew zero.
        assert skew(p,add(act(radial,p),lift((2,1,-4))))==0
        seen['launches']+=1
        for i,j in ((1,0),(0,1),(-1,4),(3,-2),(R(5,3),R(-1,9))):
            z=add(add(act(i,p),act(j,v)),lift((4,8,-6)))
            assert beta(z)==j
            assert T(T(z))==z
            assert centre(m,T(z))==centre(m,z)
            assert edges(T(z))==edges(add(act(i,p),act(j,w)))
            assert lengths(T(z))==lengths(z)
            assert force(m,T(z))==T(force(m,z))
            if j!=0:
                # Omitting the centre correction preserves all lengths here
                # but generally changes the force equation.
                bad=lambda q:add(q,act(beta(q),sub(w,v)))
                assert lengths(bad(z))==lengths(z)
                assert drift!=origin
                assert force(m,bad(z))!=bad(force(m,z))
                seen['uncorrected maps rejected']+=1
            seen['force comparisons']+=1
        # The involution extends to arbitrary positions. The isometry does not.
        outside=add(p,((1,5,-2),(2,1,-3),(7,6,-1)))
        assert T(T(outside))==outside
        if lengths(T(outside))!=lengths(outside):
            seen['failures outside the span']+=1
    assert seen['failures outside the span']>0
    return dict(seen)


def component():
    if not __debug__:raise RuntimeError('Use Python without optimization.')
    seen=Counter()
    for m,order,scale,turn in product(
            [(1,1,1),(2,3,5),(1,4,4),(31,2,1)],permutations(axes),[1,3],[-1,0,1]):
        p=add(act(scale,tuple(unit[i] for i in order)),lift((5,3,-2)))
        a,b,_=edges(p)
        c=cross(a,b)
        i=sum(m[j]*dot(z,z) for j,z in enumerate(sub(p,lift(centre(m,p)))))
        def residual(q,v):
            x,y,_=edges(q)
            rho=sum(m[j]*dot(z,z) for j,z in enumerate(sub(q,lift(centre(m,q)))))
            return 2*dot(moment(m,q,v),cross(x,y))+rho*skew(q,v)
        assert i>0
        v=add(act(R(3,7),p),act(R(turn,3),tuple(cross(c,x) for x in p)))
        for s in [0,1]:
            # Normal components need not agree. The projected moment does.
            w=tuple(add(y,act(k*s,c)) for y,k in zip(v,(-1,-3,4)))
            assert len(set(dot(x,y) for x,y in zip(edges(p),edges(w))))==1
            assert (len(set(lengths(w)))==1)==(s==0)
            assert residual(p,w)==0
            assert (skew(p,w)==0)==(turn==0)
            assert (dot(moment(m,p,w),c)==0)==(turn==0)
            seen['equal lengths and rates']+=1
            if s:seen['unequal squared speeds']+=1
        # Move one vertex at a time in its plane, breaking the rate hypothesis.
        for x in (a,b,add(a,b)):
            w=add(v,(x,origin,origin))
            assert len(set(dot(x,y) for x,y in zip(edges(p),edges(w))))>1
            if residual(p,w):
                seen['wrong rate controls rejected']+=1
            seen['wrong rate controls']+=1
    assert seen['wrong rate controls rejected']>0
    return dict(seen)

if __name__=='__main__': print(check(),component())

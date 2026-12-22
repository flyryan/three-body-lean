"""Exact Cartesian comparison, independent of the ten scalar equations.

Use the force on each side separately. For every inverse cube verify
L^3 P^2 = 1, with L the squared length. This check has no Gram matrix,
quadratic quotient or inverse-cube differentiation. Standard Python only.
"""
from fractions import Fraction as R
from itertools import product
import json,sys
from pathlib import Path

zero=(R(0),)*3
e=(R(1),R(0),R(0))
f=(R(0),R(1),R(0))
g=(R(0),R(0),R(1))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def add(*items):
    return tuple(sum(a*u[j] for a,u in items) for j in range(3))
def square(x,n):
    return sum(dot(x[i],x[n-i]) for i in range(n+1))
def at(x,i):
    return x[i] if i>=0 else R(0)
def cross(a,b,n):
    return sum(a[j]*b[n-j] for j in range(n+1))
class Inverse:
    def __init__(self):
        self.v,self.sq,self.cube,self.p,self.p2=[R(1)],[R(1)],[R(1)],[R(1)],[R(1)]
    def next(self,L,n):
        assert n>0 and len(self.v)==n
        self.v.append(L)
        self.sq.append(cross(self.v,self.v,n))
        self.cube.append(cross(self.v,self.sq,n))
        self.p.append(R(0))
        self.p2.append(cross(self.p,self.p,n))
        self.p[n]=-cross(self.cube,self.p2,n)/2
        self.p2[n]=cross(self.p,self.p,n)
        assert cross(self.cube,self.p2,n)==0
        return self.p[n]
    def replace(self,L,n):
        for xs in [self.v,self.sq,self.cube,self.p,self.p2]:
            xs.pop()
        return self.next(L,n)

def trial(N,U,V,W,A,b,k,h):
    U,V,W=map(lambda v:tuple(map(R,v)),[U,V,W])
    assert dot(U,U)==1 and dot(V,V)==1
    A,b,k,h=map(R,[A,b,k,h])
    assert 0<b<1 and k>0 and h>0
    c=1-b
    mu=2*k**3/9
    G=h+mu
    I=R(1)
    L=I*G*b*c*k**2/h
    params=I,L,dot(U,V),dot(V,W),dot(U,W),dot(W,W),A,G,h,(b-c)*k,b*c*k*k
    x,y,l,r=[U],[V],[V],[V]
    P,Q,S=Inverse(),Inverse(),Inverse()
    xs,ys=[R(0)],[R(0)]
    signal=[I]
    for n in range(1,N+1):
        # Expand the physical expression for the right-hand side before collection.
        x.append(zero)
        y.append(zero)
        P.next(square(x,n),n)
        tangents=[(R(2),x[n])]+[(-2*P.p[i],x[n-i]) for i in range(n+1)]
        for i in range(n-4+1):
            tangents.extend([(-9*h*Q.p[i]/k,l[n-4-i]),(9*h*S.p[i]/k,r[n-4-i])])
        close=add(*tangents)
        d=R(n*(n+1))
        if n==2:
            assert close==zero
            x[n]=add((A/2,U))
        else:
            x[n]=add((1/d,close),(6*dot(close,U)/(d*(d-6)),U))
        P.replace(square(x,n),n)
        tide=[(R(0),zero)]
        for i in range(n-6+1):
            tide.extend([(-9*G*b*Q.p[i],l[n-6-i]),(-9*G*c*S.p[i],r[n-6-i])])
        outer=add(*tide)
        if n==3:
            assert outer==zero
            y[n]=W
        else:
            y[n]=add((R(1,n*(n-3)),outer))
        l.append(add((1,y[n]),(c*k,x[n-2] if n>=2 else zero)))
        r.append(add((1,y[n]),(-b*k,x[n-2] if n>=2 else zero)))
        Q.next(square(l,n),n)
        S.next(square(r,n),n)
        raw=add((2,x[n]),*((-2*P.p[i],x[n-i]) for i in range(n+1)),*tangents[n+2:])
        assert raw==add((d,x[n])) and outer==add((n*(n-3),y[n]))
        signal.append(I*square(y,n)+(L*square(x,n-4) if n>=4 else 0))
    return [str(v) for v in params],[str(v) for v in signal]

def cases():
    u=(R(2,3),R(1,3),R(2,3))
    for n,(U,V,W),(a,b,k,h) in product([24],[
        (e,e,zero), (e,add((-1,e)),e), (e,f,zero), (e,f,g),
        (u,f,add((2,u),(-3,f))), (f,u,(R(-1,5),R(4,7),R(-3,8)))],
        [(0,R(1,2),R(3,2),2),(R(-1,3),R(1,3),R(2,5),R(1,2)),(2,R(3,4),1,1)]):
        yield trial(n,U,V,W,a,b,k,h)

def check(record=None):
    rows=list(cases())
    if record is not None:
        found=json.loads(Path(record).read_bytes())['cartesian']
        assert len(found)==len(rows)
        for data,(inputs,replies) in zip(found,rows):
            assert data['input']==inputs
            assert data['responses']==replies
    print(len(rows),'cases,',sum(len(x) for _,x in rows),'exact coefficients')
if __name__=='__main__':
    check(sys.argv[1] if len(sys.argv)>1 else None)

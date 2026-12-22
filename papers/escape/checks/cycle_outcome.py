"""Exact centered controls for a cyclic change of the three labels."""
from fractions import Fraction as F
from itertools import product
def turn(a):
    return a[1:]+a[:1]
def add(*v):
    return tuple(map(sum,zip(*v)))
def mul(c,v):
    return tuple(c*x for x in v)
def sub(x,y):
    return add(x,mul(-1,y))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
def mean(m,p):
    return mul(F(1,sum(m)),add(*(mul(t,x) for t,x in zip(m,p))))
def centered(m,p):
    return tuple(sub(x,mean(m,p)) for x in p)
def edges(p):
    return tuple(sub(p[j],p[i]) for i,j in ((0,1),(1,2),(0,2)))
def raw(p,v):
    return sum(edges(v)[:2]+edges(p)[:2],())
def rotate(x):
    return sum((x[i+3:i+6]+mul(-1,add(x[i:i+3],x[i+3:i+6])) for i in (0,6)),())
def controls():
    for m,x,y,h,r in product(((1,2,3),(2,1,2),(1,1,1),(7,5,4)),(1,7),(-1,1),(-3,1,4),range(3)):
        a=tuple(map(F,turn((1,2,2)) if r==1 else ((2,1,-2) if r else (1,0,0))))
        b=tuple(map(F,turn((2,1,-2)) if r==1 else ((1,2,2) if r else (0,1,0))))
        l=(3 if r else 1)*x
        assert dot(a,b)==0 and dot(a,a)*x*x==l*l
        u=mul(x,a)
        w=mul(y*x,b)
        p=centered(m,((2,5,-1),add((2,5,-1),mul(3,u)),add((2,5,-1),mul(3,u),mul(4,w))))
        v=centered(m,((3,7,2),(h,0,-h),(-3,x,5)))
        yield m,p,v,l

def read(m,q,v):
    assert not any(mean(m,v))
    return sum(a*dot(x,x) for a,x in zip(m,v)),add(*(mul(a,cross(y,x)) for a,y,x in zip(m,q,v)))
n=count=0
for m,p,v,l in controls():
    n+=1
    omega=(l,1,-1)
    rigid=tuple(cross(q,omega) for q in p)
    A=mean(m[:2],p[:2])
    q=(A,A,p[2])
    r=tuple(sub(x,y) for x,y in zip(p,q))
    a,b=read(m,q,q)[0],read(m,r,r)[0]
    assert a>0 and b>0
    H,L=read(m,p,rigid)
    seen=set()
    for t in map(F,(0,1,-1,3,8,F(1,7))):
        x=(a-b*t*t)/(a+b*t*t)
        y=2*a*t/(a+b*t*t)
        u=tuple(add(w,mul(x,z),mul(y,e)) for w,z,e in zip(rigid,q,r))
        assert read(m,p,u)==(H+a,L)
        assert u not in seen
        seen.add(u)
        count+=1
    # Reaching the rigid velocity preserves momentum but reduces kinetic energy.
    assert H+a>H
assert count==6*n
print("PASS",n,"rigid minima,",count,"distinct same-level comparisons in sixes")

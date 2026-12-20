"""Independent test of the distinction between planar states and collinear positions."""
from fractions import Fraction as F
from itertools import product

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def cross(x,y):
    return tuple(x[i]*y[j]-x[j]*y[i] for i,j in ((1,2),(2,0),(0,1)))
def sumv(v):
    return tuple(map(sum,zip(*v)))
def mul(c,x):
    return tuple(c*a for a in x)

cases=0
for m,points,j,k in product(((1,1,1),(1,3,7),(5,2,3)),((-5,0,2),(-1,1,2),(1,3,4)),range(-5,6),range(1,6)):
    a=F(dot(m,points),sum(m))
    x=tuple(t-a for t in points)
    X=tuple((u,0,0) for u in x)
    c=tuple(F(k*(x[(i+1)%3]-x[(i+2)%3]),m[i]) for i in range(3))
    assert dot(m,c)==dot(m,x)==dot(tuple(u*t for u,t in zip(m,x)),c)==0
    U=sum(F(m[i]*m[d],abs(x[i]-x[d])) for i in range(3) for d in range(i))
    def data(plane):
        v=tuple((0,j*u+z,0) if plane else (0,j*u,z) for u,z in zip(x,c))
        assert sumv(mul(w,r) for w,r in zip(m,v))==(0,0,0)
        H=sum(F(w,2)*dot(r,r) for w,r in zip(m,v))-U
        L=sumv(mul(w,cross(q,r)) for w,q,r in zip(m,X,v))
        triple=dot(sub(X[1],X[0]),cross(sub(v[1],v[0]),sub(v[2],v[0])))
        assert (triple==0)==(plane or j==0)
        assert L==(0,0,j*sum(u*t*t for u,t in zip(m,x)))
        return H,L
    assert data(True)==data(False)
    cases+=1
print(f"PASS {cases} pairs at identical collinear positions, energy and angular vector, including {cases//11} zero-spin pairs")

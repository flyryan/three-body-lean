"""Exact modular degree-two tests on positive, negative and zero energy, and a planar control.
These are diagnostics only. Degree two cannot certify any of these launches at all degrees.
"""
from fractions import Fraction as F
from pathlib import Path
import runpy

tool=runpy.run_path(str(Path(__file__).with_name("launch_window.py")))
def red(a,p):
    return a.numerator*pow(a.denominator,-1,p)%p
def sq(q):
    return sum(a*a for a in q)
def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))
def cross(a,b):
    return tuple(a[i]*b[j]-a[j]*b[i] for i,j in ((1,2),(2,0),(0,1)))
def check(M,d,planar,p):
    A,B,C=M
    X=(3,0,0)
    W=(0,4,0)
    u=(2,1,0)
    w=(1,3,0 if planar else 2)
    triangles=((A*B,X,u),(A*C,W,w),(B*C,diff(W,X),diff(w,u)))
    K=F(sum(a*sq(b) for a,_,b in triangles),2*sum(M))
    U=F(A*B,3)+F(A*C,4)+F(B*C,5)
    L=tuple(F(sum(a*cross(b,c)[i] for a,b,c in triangles),sum(M)) for i in range(3))
    assert sq(L)>0
    scale=d*K/U
    H=scale*K-scale**2*U
    assert (H>0)-(H<0)==(d<1)-(d>1)
    mass=tuple(red(scale*m,p) for m in M)
    assert all(mass) and sum(mass)%p
    Y=tuple(2*b-a for a,b in zip(X,W))
    V=tuple(2*b-a for a,b in zip(u,w))
    # The first 88 rows are the sharp lower bound at degree two when rank is full.
    J=tool["jets"](X,Y,u,V,87,p,mass)
    dims,last=tool["rank"](J,2,p,False)
    if planar:
        assert dims[1]<=9 and dims[2]<88
    else:
        # 1+12+78, less the three independent equations for angular momentum.
        assert dims==[1,13,88] and last==87,(M,d,p,dims,last)
    return H,tuple(scale*x for x in L),dims
count=0
for M in ((1,1,1),(2,3,5),(5,2,9)):
    for d in (F(1,2),F(1),F(2)):
        for planar in (False,True):
            a=check(M,d,planar,1000003)
            b=check(M,d,planar,1000033)
            assert a==b
            print(M,"mass scale factor",d,"planar",planar,"H",a[0],"L",list(map(str,a[1])),"ranks",a[2])
            count+=1
print(f"PASS {count} rational starts in two prime fields across all three energy signs, including planar failures at nonzero angular momentum")

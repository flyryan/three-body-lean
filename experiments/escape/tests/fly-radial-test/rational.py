"""Recover all residues from absolute-particle impulses, using only rational arithmetic."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from math import comb

def combine(m,forces):
    x,y,z=forces
    a,b,c=m
    v1=-b*x-c*z
    v2= a*x-c*y
    v3= a*z+b*y
    return (v2-v1,v3-v2,v3-v1)

def response(m,d,h,s,p,q):
    T=[s+u for u in h]
    B=[p,q,p+q]
    S=[1/(2*t*t) for t in T]
    col=lambda data:combine(m,[j/u**3 for j,u in zip(data,d)])
    U=col([u/t for u,t in zip(d,T)])
    U1=col([r*i for r,i in zip(S,B)])
    # Differentiate (v/R + (X-Tv)/(R(R+T))) in the actual kick.
    # The two coordinates at orders 0 and 1 are respectively along the line
    # and in a transverse direction. Along a radial line dR=dT to this order.
    W0=[]; W1=[]
    for t,u,k,l,b,r in zip(T,d,U,U1,B,S):
        dt=dr=k/u
        ds=-r*r*(3*t*dr+t*dt)
        W0.append(-u*dr/(t*t)+(k-u*dt)*r)
        W1.append(l*r+b*ds)
    proj=lambda a:d[1]*a[0]-d[0]*a[1]
    return (-proj(col(W0)),proj(col(W1)),proj(U1))

def mul(poly,x):
    return [v*x+w for v,w in zip(poly+[0],[0]+poly)]

def ev(poly,x,j=0):
    return sum((poly[i]*comb(i,j)*x**(i-j) for i in range(j,len(poly))),Q(0))

def recover(m,d,h,p,q):
    den=[Q(1)]
    for z in h:
        for _ in range(4):den=mul(den,z)
    basis=[Q(1)];num=[[Q(0) for _ in range(11)] for _ in range(3)]
    start=1+int(max(map(abs,h)))
    for i in range(15):
        s=Q(start+i)
        for yi,row in zip(response(m,d,h,s,p,q),num):
            delta=yi*ev(den,s)-ev(row,s)
            if i>=11:assert delta==0
            else:
                u=delta/ev(basis,s)
                for j,r in enumerate(basis):row[j]+=u*r
        basis=mul(basis,-s)
    values=[]
    for z in h:
        D=[ev(den,-z,k+4) for k in range(4)]
        assert D[0] and all(ev(den,-z,k)==0 for k in range(4))
        out=[]
        for row,t in zip(num,[3,3,2]):
            L=[]
            for k in range(4):
                L.append((ev(row,-z,k)-sum(L[i]*D[k-i] for i in range(k)))/D[0])
            out.append(L[t])
        values.append(out)
    return list(zip(*values))

def test(a,b,c,x,y,p,q,count,required=False):
    m=a,b,c=tuple(map(Q,(a,b,c)))
    x,y,p,q=map(Q,(x,y,p,q))
    z=x+y
    d=(x,y,z)
    alpha=tuple(-u/v for u,v in zip(combine(m,[1/t**2 for t in d]),d))
    u=alpha[1]-alpha[0]
    if u==0:
        assert not required
        count['central']+=1
        return
    assert z*alpha[2]==x*alpha[0]+y*alpha[1]
    A,B=c*(a*z+b*y),a*(c*z+b*x)
    t=(A*y+B*x)/z
    r=-t*y*p/x+(t-3*B)*q
    s=(3*A-t)*p+t*x*q/y
    long,tran,pole=recover(m,d,alpha,p,q)
    assert long==(x*t/(x**3*y**3*u**2),-y*t/(x**3*y**3*u**2),(y-x)*t/(x**3*y**3*u**2))
    assert tran==tuple(v/(x*y*u)**3 for v in (-s,r,s-r))
    assert pole==((a*z+b*y)*p/(2*x**3),-(c*z+b*x)*q/(2*y**3),(c*y-a*x)*(p+q)/(2*z**3))
    assert any(pole)==bool(p or q)
    if (p or q) and (not r and not s):
        assert 3*A*B==(A+B)*t and B*p+A*q and long[0]
        count['rank_failure']+=1
    if required:assert not r and not s and p and q
    for k in (2,-1,Q(1,2)):
        assert k*long[0]!=long[0]
        if r or s:assert (k*tran[0],k*tran[1])!=tran[:2]
        count['bad_scalings']+=1+int(bool(r or s))
    count['regular']+=1
    if x==y:count['equal_gaps']+=1
    if not p and not q:count['radial']+=1
    if not (B*p+A*q):count['spin_zero']+=1

def run():
    count=Counter()
    for a,b,c in ((1,1,1),(3,1,4),(1,32,2),(2,32,1),(3,7,3)):
        for x,y in ((1,1),(2,3),(3,2),(3,5),(5,3)):
            for p,q in ((0,0),(1,-5),(0,-1),(-5,1),(1,0),(c*(a*(x+y)+b*y),-a*(c*(x+y)+b*x))):
                test(a,b,c,x,y,p,q,count)
    for t in (1,2,3):
        test(t,32*t,2*t,3,5,1,-5,count,True)
        test(2*t,32*t,t,5,3,-5,1,count,True)
    assert count['central'] and count['rank_failure']>=6 and count['spin_zero']>count['radial']
    print('PASS',dict(count))

if __name__=='__main__':run()

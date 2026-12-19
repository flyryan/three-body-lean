#!/usr/bin/env python3
"""Exact controls for the velocity comparison. Run with Python 3.10+."""
from fractions import Fraction as F
from itertools import product, permutations

if not __debug__:
    raise SystemExit("Keep assertions enabled")
O = (F(0),)*3
I = tuple(F(i == 0) for i in range(3))
J = tuple(F(i == 1) for i in range(3))
L = tuple(F(i == 2) for i in range(3))
def add(x,y): return tuple(i+j for i,j in zip(x,y,strict=True))
def smul(t,x): return tuple(t*i for i in x)
def sub(x,y): return add(x,smul(-1,y))
def dot(x,y): return sum(i*j for i,j in zip(x,y,strict=True))
def cross(x,y):
    a,b,c=x
    i,j,k=y
    return (b*k-c*j,c*i-a*k,a*j-b*i)
def edges(p):
    x,y=p[:3],p[3:]
    return (x,y,add(x,y))
def pairmass(m):
    a,b,c=m
    return (a*b,b*c,a*c)
def metric(m,p,q):
    return sum(a*dot(x,y) for a,x,y in zip(pairmass(m),edges(p),edges(q),strict=True))
def spin(m,p,q):
    v=O
    for a,x,y in zip(pairmass(m),edges(p),edges(q),strict=True):
        v=add(v,smul(a,cross(x,y)))
    return v
def bary(m,p):
    x,y,z=edges(p)
    a,b,c=m
    h=smul(-1/sum(m),add(smul(b,x),smul(c,z)))
    return (h,add(h,x),add(h,z))
def physical(m,p,q):
    a,b=O,O
    w=F(0)
    for c,x,y in zip(m,bary(m,p),bary(m,q),strict=True):
        a=add(a,smul(c,x))
        b=add(b,smul(c,cross(x,y)))
        w+=c*dot(y,y)
    assert a==O and smul(sum(m),b)==spin(m,p,q)
    assert sum(m)*w==metric(m,q,q)
def mix(m,p,a,b,d):
    i,j,k=pairmass(m)
    c=(i*b+k*(b+d-a))/(j+k)
    x,y,_=edges(p)
    u=add(smul(a,x),smul(b,y))+add(smul(c,x),smul(d,y))
    assert spin(m,p,u)==O
    return u
def turn(m,p,w):
    assert any(w)
    return sub(p,smul(2*metric(m,p,w)/metric(m,w,w),w))
def rotor(e,p):
    return cross(e,p[:3])+cross(e,p[3:])
def adjust(m,p,e,w):
    a=rotor(e,p)
    b=spin(m,p,a)
    assert b==smul(metric(m,p,p),e)
    assert b!=O
    i=next(i for i,r in enumerate(b) if r)
    t=sub(w,smul(spin(m,p,w)[i]/b[i],a))
    assert spin(m,p,t)==O
    return t
def area_rate(p,u):
    return add(cross(u[:3],p[3:]),cross(p[:3],u[3:]))
def run():
    masses=list(permutations(map(F,(1,2,5))))+[(F(1),)*3,(F(1,200),F(3,2),F(11))]
    planes=((I,J),(L,I),((F(2),F(1),F(-3)),(F(-1),F(5),F(1))))
    counts=dict(states=0,reflections=0,lineups=0,adjustments=0,crossings=0,opposites=0)
    for m,(e,f),(a,b),sign in product(masses,planes,
        [(0,1),(F(1,17),F(-1,100)),(1,0),(-3,0),(F(-1,3),0)],[-1,0,1]):
        p=e+add(smul(a,e),smul(b,f))
        assert all(x!=O for x in edges(p))
        n=cross(e,f)
        rot=rotor(n,p)
        v=add(smul(sign,rot),mix(m,p,F(2),F(1),F(-1)))
        physical(m,p,v)
        assert spin(m,p,v)==smul(sign*metric(m,p,p),n)
        counts['states']+=1
        normal=mix(m,p,F(3),F(-2),F(1))
        assert any(normal)
        # Choose a tangent vector in the angular kernel by exact linear elimination.
        h=next(t for t in [mix(m,p,F(i),F(j),F(k)) for i,j,k in
            [(1,0,1),(0,1,0),(1,0,0),(0,0,1)]]
            if metric(m,v,t)!=0)
        tangent=next(z for z in (sub(w,smul(metric(m,v,w)/metric(m,v,h),h))
            for w in [normal,p,mix(m,p,F(0),F(1),F(0))]) if any(z))
        assert metric(m,v,tangent)==0 and spin(m,p,tangent)==O
        for s in [F(-1),F(0),F(1,31),F(1,2),F(1)]:
            w=add(tangent,smul(s,sub(normal,tangent)))
            if not any(w):
                assert s not in (0,1)
                continue
            t=turn(m,v,w)
            if s==0: assert t==v
            assert spin(m,p,t)==spin(m,p,v)
            assert metric(m,t,t)==metric(m,v,v)
            assert turn(m,t,w)==v
            if t!=v: assert turn(m,v,sub(t,v))==t
            physical(m,p,t)
            counts['reflections']+=1
        if sign==0:
            assert turn(m,v,smul(-2,v))==smul(-1,v)
            counts['opposites']+=1
        for u in [e+O,O+f,f+e]:
            w=adjust(m,p,n,u)
            assert adjust(m,p,n,w)==w
            counts['adjustments']+=1
        if b==0:
            assert area_rate(p,mix(m,p,F(-1),F(2),F(3)))==O
            counts['lineups']+=1
            for g in (f,n):
                w=adjust(m,p,cross(e,g),O+g)
                assert area_rate(p,w)!=O
                # Exact product rule at the crossing, where the area vector itself is zero.
                assert cross(w[:3],w[3:])==O
                for r in [F(1,101),F(-1,12)]:
                    x,y,_=edges(add(p,smul(r,w)))
                    assert cross(x,y)==smul(r,area_rate(p,w))
                counts['crossings']+=1
    print("Exact rational controls passed")
    for k,v in counts.items(): print(k,v)
    print("These finite tests do not certify persistence or the prime-ideal arguments.")
if __name__=="__main__":
    run()

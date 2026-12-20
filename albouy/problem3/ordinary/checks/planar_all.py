"""Exact modular polynomial tests in a plane. Reuse launch_window.py for
the Newton recurrence and for attribution to S. Ernst's initial-jet method.
The bounded tests are separate from the all-degree proof.
"""
from pathlib import Path
from runpy import run_path
from fractions import Fraction as R
from math import comb

window = run_path(str(Path(__file__).with_name("launch_window.py")))
jets, rank = window["jets"], window["rank"]
m = (2,3,5)
def cross(x,y):
    return x[0]*y[1]-x[1]*y[0]
def norm(x):
    return sum(t*t for t in x)
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def data(d,k,sign):
    q = [(0,0),(6*d,0),(3*d,4*d*sign)]
    w = [(0,0),(R(1,k),R(2*sign,k)),(R(3,2*k),R(5*sign,2*k))]
    E,L = R(0),R(0)
    for i,j,dist in [(0,1,6*d),(0,2,5*d),(1,2,5*d)]:
        x,u = sub(q[j],q[i]),sub(w[j],w[i])
        assert norm(x)==dist**2
        E += m[i]*m[j]*(R(norm(u),2*sum(m))-R(1,dist))
        L += m[i]*m[j]*R(cross(x,u),sum(m))
    assert E == R(49,8*k*k)-R(6,d) and L == R(69*sign*d,20*k)
    return E,L
def run(d,k,sign,p):
    a = pow(k,-1,p)
    j = jets((6*d,0,0),(0,8*d*sign,0),(a,2*sign*a,0),(2*a,3*sign*a,0),155,p,m)
    assert all(not any(j[i]) for i in (2,5,8,11))
    # All monomials through cubics modulo angular momentum and its
    # products with monomials of degree at most one.
    t = [c for i,c in enumerate(j) if i%3!=2]
    u = rank(t,3,p,False)
    assert rank([c[:-1] for c in t],3,p,False)[0][-1] == 155
    return u
target = [comb(8+d,d)-(comb(8+d-2,d-2) if d>=2 else 0) for d in range(4)]
count = 0
for p in (1009,1013):
    for d,k,s in [(1,1,1),(48,7,0),(1,7,-1)]:
        for sign in (-1,1):
            E,L = data(d,k,sign)
            assert (E>0)-(E<0)==s and sign*L>0
            r = run(d,k,sign,p)
            print(p,E,L,r)
            assert r==(target,155)
            count += 1
    # One motion lies on a line, so the analogous full-rank assertion fails.
    j = jets((6,0,0),(16,0,0),(1,0,0),(2,0,0),155,p,m)
    t = [c for i,c in enumerate(j) if i%3!=2]
    b = rank(t,3,p,False)[0][-1]
    assert b<=comb(7,3)
    print(p,"straight",b)
print(f"PASS {count} signed nonzero angular tests through cubic degree, rank 156 at order 155, "
      "rank 155 with the last row removed, two straight controls below 156")

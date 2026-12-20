"""Exact point-pair tests of Kepler specialization, including opposite bearings and radial states."""
from fractions import Fraction as F
from itertools import product

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(t,a): return tuple(t*x for x in a)
def sub(a,b): return add(a,mul(-1,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cr(a,b): return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))

z=(F(0),)*3
i=(F(2,3),F(1,3),F(-2,3))
j=(F(1,3),F(2,3),F(2,3))
w=cr(i,j)
assert dot(w,w)==dot(i,i)==dot(j,j)==1 and dot(i,j)==0
ns=[mul(-1,i)]+[add(mul((1-t*t)/(1+t*t),i),mul(2*t/(1+t*t),j)) for t in map(F,range(-4,5))]
assert all(dot(n,n)==1 for n in ns)
def read(k,P):
    r,n,u=P
    assert r>0
    H=cr(mul(r,n),u)
    return H,sub(cr(u,H),mul(k,n)),dot(u,u)-2*k/r

def pair(k,S,T):
    (r,N,U),(b,n,v)=S,T
    H,A,e=read(k,S)
    assert (H,A,e)==read(k,T)
    assert b==2*k/(dot(v,v)-e)
    W=add(n,N)
    if W==z:
        assert H!=z and N==mul(-1,n)
        return 0
    s=dot(sub(U,v),W)/dot(W,W)
    assert sub(U,v)==mul(s,W)
    def B(x):return add(mul(k,x),mul(s,cr(x,H)))
    assert B(B(n))==mul(k*k+s*s*dot(H,H),N)
    return 1

ok=opposite=radial=wrong=0
for k in (F(5,4),F(9,4),F(23,2)):
    for L,A in product((F(-2),F(1,2)),(z,mul(k,i),mul(k/2,j),mul(4*k,j))):
        H=mul(L,w)
        points=[(dot(H,H)/(k+dot(A,n)),n,
                mul(1/dot(H,H),cr(H,add(A,mul(k,n))))) for n in ns if k+dot(A,n)>0]
        for s,t in product(points,repeat=2):
            if pair(k,s,t):ok+=1
            else:opposite+=1
        for r,n,v in points:
            h=read(k,(r,n,v))
            assert h==(H,A,(dot(A,A)-k*k)/dot(H,H))
            assert read(k,(r,n,mul(-1,v)))!=h
            wrong+=1
    for e in (F(-2),F(0),F(1)):
        points=[(2*k/(v*v-e),i,mul(v,i)) for v in map(F,range(-4,5)) if v*v>e]
        for s,t in product(points,repeat=2):
            assert pair(k,s,t)
            radial+=1
        for r,n,v in points:
            h=read(k,(r,n,v))
            assert read(k,(r,n,mul(-1,v)))==h
            assert read(k,(2*r,n,v))[:2]==h[:2] and read(k,(2*r,n,v))[2]!=h[2]
            wrong+=1
assert min(ok,opposite,radial,wrong)>0
print('PASS',ok,'rotating chord pairs,',opposite,'opposite bearings,',radial,'radial pairs,',wrong,'false matches rejected')

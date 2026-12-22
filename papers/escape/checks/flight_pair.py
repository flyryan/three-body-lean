"""Compare the three scalar intercept conditions with the two Cartesian exchange maps."""
from itertools import product

def dot(u,v):
    return sum(x*y for x,y in zip(u,v))
def plus(u,v):
    return tuple(x+y for x,y in zip(u,v))
def mul(k,u):
    return tuple(k*x for x in u)
def vec(x,y,z):
    return plus(plus(mul(x,(1,2,2)),mul(y,(2,1,-2))),mul(z,(-2,2,-1)))
def cross(u,v):
    return tuple(u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3))

cases=passed=both=0
dropped=[0,0,0]
for c,h in product((1,3,7),(-5,-2,1,4)):
    x,y=vec(c,h,0),vec(c,-h,0)
    assert dot(x,x)==dot(y,y)!=dot(plus(x,y),plus(x,y))
    N=cross(x,y)
    assert dot(N,N)>0
    for a,b,d,e,f,g in product((-1,0,1),repeat=6):
        u,v=vec(a,b,d),vec(e,f,g)
        eqs=(dot(x,u)==dot(y,v),dot(y,u)==dot(x,v),dot(N,u)**2==dot(N,v)**2)
        matches=sum(vec(a,-b,s*d)==v and vec(e,-f,s*g)==u for s in (-1,1))
        assert all(eqs)==bool(matches)
        assert (matches==2)==(all(eqs) and d==g==0)
        cases+=1
        passed+=bool(matches)
        both+=matches==2
        for i in range(3):
            dropped[i]+=int(not eqs[i] and sum(eqs)==2)
assert min(dropped)>0 and 0<both<passed<cases
print("PASS",cases,"placements,",passed,"exchange symmetries,",both,"allow both orientations")
print("PASS removing one scalar permits",*dropped,"false positives respectively")

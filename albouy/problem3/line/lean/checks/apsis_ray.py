"""Exact signed radial launches, specialization to directions, and wrong-radius controls."""
from fractions import Fraction as Q
from itertools import product

def vec(x,v):
    return tuple(x * z for z in v)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def norm2(x):
    return dot(x,x)

def sphere(a,b):
    w = 1+a*a+b*b
    return 2*a/w, 2*b/w, (1-a*a-b*b)/w

def pick(v):
    x,y,z = v
    return z*(x-2*y)==0

# Equal masses 1, G=4/5, adjacent central ratio 1. The two gaps have
# length r. Evaluate directly on (-r n,0,r n), (-u n,0,u n).
def energy(n,r,u):
    kin = (norm2(vec(-u,n))+norm2(vec(u,n)))/2
    return kin - Q(4,5)*(2/r+1/(2*r))

dirs = {sphere(Q(a,2),Q(b,2)) for a,b in product(range(-4,5),repeat=2)}
dirs.add((Q(0),Q(0),Q(-1)))
good=miss=invalid=zero=0
for h,n,j in product((-1,0,1),dirs,range(-9,10)):
    assert norm2(n)==1
    u=Q(j,3)
    if u*u<=h:
        invalid+=1
        continue
    r=2/(u*u-h)
    assert r>0
    X,U=vec(r,n),vec(u,n)
    assert dot(X,U)==r*u and norm2(X)==r*r
    assert pick(vec(1/r,X)) == pick(n)
    assert energy(n,r,u)==h==energy(n,r,-u)
    assert energy(n,r+Q(1,7),u)!=h
    # Direct force on the leftmost body from the middle and far one.
    acceleration = Q(4,5)*(1/(r*r)+1/((2*r)**2))
    assert acceleration>0 and acceleration==1/(r*r)
    if pick(n):good+=1
    else:miss+=1
    if not u:zero+=1
assert min(good,miss,zero,invalid)>0
print("PASS",len(dirs),"directions,",good,"retained,",miss,"excluded,",invalid,
      "incompatible speeds,",zero,"turning states,",good+miss,"radius faults rejected")

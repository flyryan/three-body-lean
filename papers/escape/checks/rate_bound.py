"""Count full velocities by independent relative readings and check sharp overcounting."""
from itertools import product
from fractions import Fraction as Q
from math import prod
tests=loose=exact=extras=0
for a,b,c in [(1,1,1),(2,3,7),(4,1,2),(9,11,5)]:
    m=a+b+c
    for mask in product([0,1],repeat=6):
        sets=[[-1,1] if k else [0] for k in mask]
        bound=prod(map(len,sets))
        # At one placement and energy keep a single kinetic-energy slice.
        out={}
        for r in product(*sets):
            q1=[Q(-(b+c)*r[i]-c*r[i+3],m) for i in range(3)]
            q2=[q1[i]+r[i] for i in range(3)]
            q3=[q2[i]+r[i+3] for i in range(3)]
            assert all(a*x+b*y+c*z==0 for x,y,z in zip(q1,q2,q3))
            K=sum(k*sum(u*u for u in w) for k,w in zip((a,b,c),(q1,q2,q3)))/2
            out.setdefault(K,set()).add(tuple(q1+q2+q3))
        assert sum(map(len,out.values()))==bound
        for velocities in out.values():
            recovered=[{u[3+i]-u[i] for u in velocities} for i in range(6)]
            assert all(s==set(t) for s,t in zip(recovered,sets))
            assert len(velocities)<=bound
            tests+=1
            loose+=int(len(velocities)<bound)
            exact+=int(len(velocities)==bound)
        extras+=int(len(out)>1)
assert loose and exact
print(f"PASS {tests} energy fibers, {exact} attaining the product and {loose} with strict inequality across {extras} split examples.")

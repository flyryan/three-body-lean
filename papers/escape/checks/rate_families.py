"""Compare angular and energy constraints at the same positions in several containing families."""
from fractions import Fraction as Q
from itertools import product
D=range(3)
def cross(x,y):
    return [x[(i+1)%3]*y[(i+2)%3]-y[(i+1)%3]*x[(i+2)%3] for i in D]
def level(q,w,m):
    return (tuple(sum(a*r[i] for r,a in zip(w,m)) for i in D),
            tuple(sum(a*cross(x,y)[i] for x,y,a in zip(q,w,m)) for i in D),
            sum(a*sum(t*t for t in x) for x,a in zip(w,m))/2)
all_checks=bad=placements=0
for a,b,d,x,y in product([1,3],[1,2,7],[1,3],[-2,1],[2,3]):
    # Symmetry about the y axis interchanges particles 1 and 3.
    m=[a,b,a]
    q=[(-x,b*y,0),(0,-2*a*y,0),(x,b*y,0)]
    # The allowed rates (u,r) on fixed axes have energy a u² + a b(2a+b)r².
    def w(u,r):
        return [(-u,b*r,0),(0,-2*a*r,0),(u,b*r,0)]
    target=level(q,w(Q(d),0),m)
    seen=set()
    c=b*(2*a+b)
    for j in range(-23,24):
        t=Q(j,53)
        u=d*(1-c*t*t)/(1+c*t*t)
        r=2*d*t/(1+c*t*t)
        v=w(u,r)
        assert level(q,v,m)==target
        assert all(z[2]==0 for z in v)
        assert v[0][0]+v[2][0]==v[0][1]-v[2][1]==0
        seen.add(v[1][1]-v[0][1])
        all_checks+=1
        if j:
            assert level(q,w(u,r*2),m)!=target
            bad+=1
    assert len(seen)>23
    placements+=1
print(f"PASS {all_checks} common rate choices over {placements} placements and {bad} deformations rejected.")

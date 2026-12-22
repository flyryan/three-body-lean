"""Sharp endpoints at one fixed energy, using velocities along two axes."""
from itertools import product
from fractions import Fraction as Q
internal=end=outside=0
for a,b,c,r in product((1,2,5),(1,3,9),(1,4),range(1,6)):
    # velocities 1,2 are antiparallel; the third particle remains at rest
    K=Q(a*b*r*r,2*(a+b))
    for j in range(-7,8):
        x,y=Q(2*j,j*j+1),Q(1-j*j,1+j*j)
        v=[[-Q(b*r,a+b)*d for d in (x,y)],[Q(a*r,a+b)*d for d in (x,y)],[Q(0)]*2]
        assert sum(m*(s*s+t*t) for m,(s,t) in zip((a,b,c),v))==2*K
        u=v[1][0]-v[0][0]
        P=2*(a+b)*K-a*b*u*u
        assert P==a*b*r*r*y*y
        if P:
            for drift in (-1,1):
                w=u+drift*(r-abs(u))/2
                assert a*b*w*w < 2*(a+b)*K
            internal+=1
        else:
            assert abs(u)==r
            end+=1
            for drift in (Q(1,1000),Q(1,10**55)):
                assert a*b*(abs(u)+drift)**2>2*(a+b)*K
                outside+=1
assert end and internal
print(f"PASS {internal} interior states, {end} boundary states and {outside} outward displacements rejected.")

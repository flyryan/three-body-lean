"""Exact tests of exceptional dates on parametrized algebraic ranges."""
from fractions import Fraction as Q
from itertools import product

# The reading in [-1,1] is (1-r^2)/(1+r^2). Use a polynomial parameter.
# Checking just one observation can miss an endpoint of even multiplicity.
tests=edges=diff=0
for center,h,k in product(range(-7,8),(1,2,3),range(1,6)):
    def reading(t):
        r=((t-center)*(t-center-h))**k
        return (1-r*r)/(1+r*r)
    for t in (center,center+h):
        assert reading(Q(t))==1
        edges+=1
        for side in (-1,1):
            for distance in [Q(1,7),Q(1,10**10)]:
                u=reading(t+side*distance)
                assert -1<u<1
                diff+=1
    for j in range(20):
        v=reading(Q(max(0,center+h)+1+j*j))
        assert -1<v<1
        tests+=1
# Rational points on the circle generate arbitrarily many returns on a
# periodic model. This part needs no floating-point time evaluations.
u,v=Q(1),Q(0)
hits=0
for i in range(400):
    hits+=int(abs(u)==1)
    u,v=-v,u
assert hits==200
print(f"PASS {edges} distinct endpoint incidences, {diff} nearby times, {tests} late readings and {hits} periodic returns.")

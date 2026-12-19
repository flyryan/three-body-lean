"""Exact tests of the opening perturbation and the product test on all probes."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from math import isqrt
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from sphere import I,J,L,O,add,smul,dot,cross,pairmass,metric,spin,edges,physical,rotor
if not __debug__:
    raise SystemExit("Keep assertions enabled")


def length(x):
    r = dot(x,x)
    n = F(isqrt(r.numerator),isqrt(r.denominator))
    assert n>0 and n*n==r
    return n


def potential(m,p):
    return sum(a/length(x) for a,x in zip(pairmass(m),edges(p),strict=True))


def kinetic(m,v):
    return metric(m,v,v)/(2*sum(m))


def opening(m,b,t,v):
    q = I+smul(b,I)
    physical(m,q,v)
    assert spin(m,q,v)==O
    h = kinetic(m,v)-potential(m,q)
    z = O+J
    w = rotor(L,q)
    c = -dot(spin(m,z,v),L)/metric(m,q,q)
    y = smul(c,w)
    assert spin(m,q,y)==smul(-1,spin(m,z,v))
    assert spin(m,z,y)==O
    p,u = add(q,smul(t,z)),add(v,smul(t,y))
    assert spin(m,p,u)==O and cross(*edges(p)[:2])==smul(t,L)
    scale = potential(m,p)/(kinetic(m,u)-h)
    assert scale>0
    x = smul(scale,p)
    physical(m,x,u)
    assert spin(m,x,u)==O
    assert kinetic(m,u)-potential(m,x)==h
    assert cross(*edges(x)[:2])==smul(scale*scale*t,L)
    return h,c


masses = [(F(1),)*3,(F(1),F(3),F(7)),(F(1,2),F(7,5),F(4)),(F(11),F(2),F(1,7))]
# Ratios of the two legs of rational right triangles, including negative signs.
legs = [F(1-r*r,2*r) for r in (-18,-9,-5,-2,2,5,9,18)]
trials = rest = axial = nonzero = 0
energy_signs = set()
order = set()
for m in masses:
    i,j,k = pairmass(m)
    for a,d in product(legs,repeat=2):
        if a==d:
            continue
        # Both moving lengths are rational. The third is exactly 1.
        t,b = 1/(d-a),a/(d-a)
        assert b and b+1
        order.add((b>0,b+1>0))
        A,B = i+k*(1+b),j*b+k*(1+b)
        for p,q,r in [(0,0,0),(1,0,0),(0,1,0),(-2,3,1),(4,-5,-1)]:
            v = (F(p),B*r,F(0),F(q),-A*r,F(0))
            h,c = opening(m,b,t,v)
            trials += 1
            rest += not any(v)
            axial += r==0
            nonzero += c!=0
            energy_signs.add((h>0)-(h<0))
assert len(order)==3 and {-1,1}<=energy_signs
print(f"Exact openings: {trials}, {rest} from rest, {axial} axial, "
      f"{nonzero} with nonzero correction. Three orders and both energy signs.")

# Different probes in an unsupported 3D state can choose different factors.
# Coplanarity removes this false positive.
def factors(n):
    x,y,z=n
    return (y,z,x*x+y*y-z*z)


def compare(vectors):
    p = [factors(cross(vectors[0],x)) for x in vectors]
    return all(0 in a for a in p), any(all(t==0 for t in a) for a in zip(*p,strict=True))


assert compare([I,J,L,O]) == (True,False)
cases = 0
for e in (I,J,L,add(I,J),add(I,L),add(add(I,J),L)):
    for f in (I,J,L,add(J,L)):
        for a,b,c,d in product(range(-2,3),repeat=4):
            l,r = compare([e,f,add(smul(a,e),smul(b,f)),add(smul(c,e),smul(d,f))])
            assert l==r
            cases += 1
print(f"Product controls: {cases} supported states and one deliberate rank-three failure.")

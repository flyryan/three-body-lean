"""Two concrete launches, with coefficients from centered pair forces and exact radial speeds."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
root=Path(__file__).resolve().parents[1]
for name,code in [
    ('Centered','bca634edc8cde74bdffb8edfb388bf5314022d04a97675b12c55f0c57b6c5c15'),
    ('Outward','958d5c1b87bcc662467a82163d3ba963f417a3ff1c7e7180f2d8670dfad2394b')]:
    assert sha256((root/'proof'/('LineCheck'+name+'.lean')).read_bytes()).hexdigest()==code
def normalized(p):
    return tuple(x-sum(p)/Q(3) for x in p)
def forces(p):
    return [sum((s-r)/abs(s-r)**3 for j,s in enumerate(p) if i!=j)
            for i,r in enumerate(p)]
def total(p,v):
    return sum(w*w for w in v)/Q(2)-sum(1/abs(r-s) for i,r in enumerate(p) for s in p[:i])
def dif(p):
    a,b,c=p
    return b-a,c-b
def row(r):
    return -r,Q(0),r
p=normalized((0,1,3))
assert total(p,row(0))==-Q(11,6)
g,h=dif(forces(p))
assert (g,h)==(-Q(67,36),Q(7,18))
assert h-2*g==Q(37,9)
assert dif(forces(row(Q(1))))==(-Q(5,4),)*2
assert total(row(Q(1)),row(Q(2)))==Q(3,2)
count=0
for i in range(1,251):
    s=Q(i,7)+Q(5,4)
    r=Q(5,2)/(s*s-Q(3,2))
    assert r>0
    for d in (-1,1):
        u=s*d
        assert total(row(r),row(u))==Q(3,2)
        assert dif(forces(row(r)))==(-Q(5,4)/r**2,)*2
        assert u*r*d>0
        count+=1
# The sign of the speed separates the halves, not the energy or their Cartesian equations.
assert count==500
print("PASS two verified Lean source digests, zero-speed shape acceleration 37/9,",
      count,"equal-energy states in opposite pairs")

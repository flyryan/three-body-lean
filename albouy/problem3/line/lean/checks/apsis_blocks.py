"""Test finite unions of orientation constraints on the unit circle with exact real parameters."""
from fractions import Fraction as Q
from itertools import product
def point(t):return ((1-t*t)/(1+t*t),2*t/(1+t*t))
def det(x,y):return x[0]*y[1]-x[1]*y[0]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def equal(x,y):return all(a==b for a,b in zip(x,y))
def square(x,y):return sum((a-b)*(a-b) for a,b in zip(x,y))
def test(g,x):
    if g is None:return Q(0)
    r=Q(1)
    for y in g:r*=square(x,y)
    return r

circle=[(Q(-1),Q(0))]+[point(Q(t,5)) for t in range(-50,51)]
lists=[None,[],circle[:1],circle[1::33],circle[2:13],circle[:1]*2]
total=miss=positive=0
for a,b in product(lists,repeat=2):
    for v in circle:
        truth=a is None or b is None or v in a or v in b
        polynomial=test(a,v)*test(b,v)
        assert (not polynomial)==truth
        if truth:positive+=1
        else:miss+=1
        total+=1
n=0
for v in circle:
    assert dot(v,v)==1
    axes=[v,(-v[0],-v[1])]
    assert not test(axes,v)
    assert all((not test(axes,w))==(not det(v,w)) for w in circle)
    n+=1
assert miss>0 and positive>0
print("PASS",total,"finite union checks,",positive,"members,",miss,"rejections,",n,"opposite pairs")

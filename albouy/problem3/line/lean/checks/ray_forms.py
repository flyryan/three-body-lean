"""Independent test of finite unions of signed orders and radial Euler pieces."""
from fractions import Fraction as Q
from itertools import permutations,product

def dot(x,y):return sum(a*b for a,b in zip(x,y))
def sign(x):return 1 if x>0 else -1
def scaled(u,N):return tuple(u*a for a in N)
def center(z):
    a=sum(z)/3
    return tuple(x-a for x in z)
def split(z):
    x,y,w=z
    return y-x,w-y,w-x
def vector(j):
    w=Q(j,2)
    return (1-w*w)/(1+w*w),2*w/(1+w*w),Q(0)
def test(j,p):
    x,y,z=p
    return (x-1,y+1,z,x*x-y*y)[j]==0
def ok(a,b,rates):
    X,Y,Z=split(a)
    t=Y/X
    U,V,W=split(b)
    r=tuple(map(abs,(X,Y,Z)))
    assert all(r)
    accel=tuple(sum(sign(z-x)/((z-x)**2) for z in a if z!=x) for x in a)
    g=split(accel)
    central=g[1]==t*g[0]
    assert central==(t in (Q(1),Q(-2),Q(-1,2)))
    assert (rates and central)==(central and V==t*U)
    return central and V==t*U

angles=list(map(vector,range(-4,5)))+[(Q(-1),Q(0),Q(0)),(Q(0),Q(0),Q(1))]
total=accepted=euler_only=rows_only=overlap=reject=0
patterns=set()
for label,j,h,d in product(permutations(range(3)),(1,2,3),(-1,0,1),(False,True)):
    raw=(Q(0),Q(1),Q(1+j))
    q=center(tuple(raw[k] for k in label))
    # All three bodies have mass one. Choose K>h and rescale the lengths.
    u=center(tuple((3*raw[k] if d else Q(4)*(k==2)) for k in label))
    K=dot(u,u)/2
    assert K>h
    L=sum(1/abs(z) for z in split(q))/(K-h)
    p=scaled(L,q)
    assert K-sum(1/abs(z) for z in split(p))==h
    X,Y,Z=split(p)
    ratio=Y/X
    o=(sign(Y/X),sign(Z/X))
    patterns.add(o)
    for n in angles:
        N=scaled(sign(X),n)
        fits=(o==(1,1) and test(2,N)) or (o==(-1,1) and test(0,N))
        fixed=ok(p,u,d) and (
            (ratio==1 and test(1,N)) or (ratio==Q(-1,2) and test(2,N)) or
            (ratio==-2 and test(2,N)))
        assert ok(p,scaled(-1,u),d)==ok(p,u,d)
        if fixed and fits:overlap+=1
        elif fixed:euler_only+=1
        elif fits:rows_only+=1
        else:reject+=1
        accepted+=int(fits or fixed)
        total+=1
assert len(patterns)==3 and min(rows_only,euler_only,overlap,reject)>0
assert total==accepted+reject and accepted==rows_only+euler_only+overlap
print("PASS",total,"states over all orders,",accepted,"accepted,",rows_only,
      "ordered only,",euler_only,"Euler only,",overlap,"both,",reject,"rejected")

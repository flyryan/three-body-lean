"""Check Kepler constants using labeled accelerations and all six body orders."""
from fractions import Fraction as F
from itertools import permutations,product
def minus(a,b):return tuple(x-y for x,y in zip(a,b))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(t,a):return tuple(t*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
n=(F(2,3),F(1,3),F(-2,3))
l=(F(1,3),F(2,3),F(2,3))
assert dot(n,n)==dot(l,l)==1 and dot(n,l)==0
examples=[(F(1),(F(1),F(1),F(1))),(F(1),(F(2),F(1),F(2))),
          (F(3,2),(F(2),F(3),F(3531,392))),(F(2),(F(2),F(3),F(397,19)))]
J=lambda t:t/abs(t)**3
total=wrong=0
kinds=set()
for (s,m),order,R,W,Z in product(examples,permutations(range(3)),(F(1,5),F(9)),
        (F(0),F(1),F(-2)),(F(0),F(-1),F(3))):
    M=sum(m)
    h=[F(0),R,R*(1+s)]
    b=sum(a*u for a,u in zip(m,h))/M
    h=[v-b for v in h]
    accel=[sum(m[j]*J(h[j]-h[i]) for j in range(3) if j!=i) for i in range(3)]
    hv=plus(scale(W,n),scale(Z,l))
    i,j,k=order
    x,y=h[j]-h[i],h[k]-h[j]
    t=y/x
    kinds.add((t<0,t< -1))
    X=scale(x,n)
    U=scale(x,hv)
    A=scale(accel[j]-accel[i],n)
    mu=m[i]+m[j]+m[k]*(J(1+t)-J(t))
    assert mu>0 and A==scale(-mu/abs(x)**3,X)
    assert scale(t,A)==scale(accel[k]-accel[j],n)
    H=cross(X,U)
    N=scale(1/abs(x),X)
    L=minus(cross(U,H),scale(mu,N))
    E=dot(U,U)-2*mu/abs(x)
    assert dot(L,L)==mu*mu+E*dot(H,H)
    dN=scale(1/abs(x),minus(U,scale(dot(N,U),N)))
    assert cross(A,H)==scale(mu,dN) and dot(A,U)+mu*dot(N,U)/abs(x)**2==0
    if Z:
        assert plus(cross(A,H),scale(mu,dN))!=(0,0,0)
        wrong+=1
    total+=1
assert (total,wrong,len(kinds))==(432,288,3)
print(f"PASS {total} direct Kepler reductions in 3 sign chambers, {wrong} wrong Lenz signs rejected")

"""Check the three signed orders directly in rational Cartesian coordinates at fixed energy."""
from fractions import Fraction as Q
from itertools import product

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def scale(a,X):return tuple(a*x for x in X)
def sign(x):return 1 if x>0 else -1
def direction(j):
    i=Q(j,3)
    return (2*i/(2+i*i),2/(2+i*i),i*i/(2+i*i))
# A nonhomogeneous equation on directed points of the unit sphere.
def good(N):
    x,y,z=N
    return (2*y+z-2)*(x+2*z)==0

positive=negative=selected=wrong=0
for i in product(((1,1,1),(1,2,3),(5,2,5)),(Q(-3),Q(-3,2),Q(-1,2),Q(1,2),Q(1),Q(4)),
                 range(-6,7),(Q(1),Q(3,5)),(Q(1,4),Q(5))):
    (a,b,c),t,j,r,K=i
    n=direction(j)
    assert dot(n,n)==1
    X=scale(r,n)
    Y=scale(t,X)
    h=K-(a*b/r+b*c/(r*abs(t))+c*a/(r*abs(1+t)))
    if h>0:positive+=1
    if h<0:negative+=1
    D,E=dot(X,X),dot(X,Y)
    for s,u in product([-1,1],repeat=2):
        # r (K-h) = ab + s bc/t + u ac/(1+t). Clear E(D+E), then square.
        M=E*(D+E)
        P=a*b*M+s*b*c*D*(D+E)+u*a*c*D*E
        accepted=D*(K-h)**2*M**2==P**2
        assert accepted==((s,u)==(sign(t),sign(1+t)))
        if not accepted:
            wrong+=1
            continue
        assert P and scale(M*(K-h)/P,X)==n
        # clear P^2 in good()
        x,y,z=scale(M*(K-h),X)
        assert ((2*y+z-2*P)*(x+2*z)==0)==good(n)
        selected+=int(good(n))
assert min(positive,negative,selected,wrong)>0
print("PASS",positive,"positive and",negative,"negative cases,",wrong,
      "false signed orders rejected,",selected,"nonhomogeneous direction matches")

"""Cross-check V3..V10 by exact formal polynomials in one variable.

Use H²D³=1, affine 4-by-4 minors and the unprojected particle forces.
This is a test of the polynomial eliminants. It proves no asymptotic
claim about solutions of the differential equations.
"""
from fractions import Fraction as Q
from itertools import permutations
from series import expand,zero,one,fmpq
from random import Random
seed=Random(26534)
def base(z):
    return Q(int(z.numerator),int(z.denominator))
def inv(d,n):
    h=[Q(1)]
    # Recover one coefficient at a time. The unknown h[k] has
    # multiplier 2 since d[0]=h[0]=1, including if z=0.
    cube=times([d,d,d],n)
    for k in range(1,n+1):
        h.append(-times([h,h,cube],k)[k]/2)
    assert times([h,h,cube],n)==[1]+[0]*n
    return h
def times(fs,n):
    p=[Q(1)]+[Q(0)]*n
    for f in fs:
        q=[Q(0)]*(n+1)
        for j,a in enumerate(f[:n+1]):
            if not a: continue
            for i in range(n+1-j):
                q[i+j]+=p[i]*a
        p=q
    return p

def run(t,p,z,m,b,r,exception=False,wrong=False):
    N=10
    T=(0,0,0,1) if exception else (0,0,1,t)
    mu=(63*m,m*(22+63*r),m*(63+22*r),63*m*r)
    lam=151*m*(1+r)/4
    u=[[[Q(i),Q(b*q)],[Q(0),Q(p*i+q)],[Q(0),Q(i)]] for i,q in enumerate(T)]
    for n in range(1,N-1):
        A=[[Q(0),Q(0),Q(0)] for _ in u]
        for i in range(4):
            for j in range(4):
                if i==j:continue
                v=[[y-x for x,y in zip(l,h)] for l,h in zip(u[i],u[j])]
                D=[(x+y+z*w)/((i-j)**2) for x,y,w in zip(*(times([s,s],n) for s in v))]
                H=inv(D,n)
                for a in range(3):
                    A[i][a]+=mu[j]*times([v[a],H],n)[n]/abs(i-j)**3
        for i in range(4):
            for j in range(3):
                c=Q(n*(n-1),2)
                u[i][j].append((A[i][j]+lam*(1+c if wrong else 1-c)*u[i][j][n])/(n*n+n))
    det=[Q(0)]*(N+1)
    for perm in permutations(range(4)):
        sign=(-1)**sum(a>b for j,b in enumerate(perm) for a in perm[:j])
        d=times([u[perm[j+1]][j] for j in range(3)],N)
        det=[x+sign*y for x,y in zip(det,d)]
    assert not any(det[:3])
    return det[3:]

def check():
    correct=changed=0
    for ex in [True,False]:
        for s in [zero,one/2,-one/2,one*7/9]:
            rows=expand(8,B=s,exceptional=ex)
            for k in range(3):
                rand=lambda: Q(seed.randint(1,13),seed.randint(2,10))
                x=(rand()-1,-rand(),rand(),(-1)**k*rand(),base(s(*[0]*6)),rand())
                expect=[base(v(*[fmpq(a.numerator,a.denominator) for a in x])) for v in rows.values()]
                assert run(*x,ex)==expect
                assert run(*x,ex,True)!=expect
                correct+=len(expect);changed+=1
    print(f"PASS {correct} volume coefficients from implicit force law and full determinant, {changed} wrong signs rejected")
if __name__=="__main__":
    check()

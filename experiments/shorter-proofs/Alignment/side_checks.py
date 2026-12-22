"""Exact tests for the plane proof. All arithmetic here is integral.
Use G a common cube multiple of the three lengths, and compute all accelerations
from the three point positions, independently of the proposed edge formulas.
"""
from itertools import product, permutations
from math import isqrt,lcm
from collections import Counter
from random import Random
import json
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def scale(n,a):return n*a[0],n*a[1]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def norm(a):return dot(a,a)
def sides(q):return [sub(q[(i+2)%3],q[(i+1)%3]) for i in range(3)]
rng=Random(35891)
cases=Counter()
def test(Q,V,m):
    edges=sides(Q)
    d=[norm(k) for k in edges]
    ls=[isqrt(n) for n in d]
    assert min(ls)>0 and [a*a for a in ls]==d
    G=lcm(*ls)**3
    acc=[]
    for i in range(3):
        g=(0,0)
        for j in range(3):
            if j==i:continue
            x=sub(Q[j],Q[i])
            g=add(g,scale(m[j]*(G//isqrt(norm(x))**3),x))
        acc.append(g)
    vel=sides(V)
    force=sides(acc)
    sgn=1 if det(*edges[:2])>=0 else -1
    def w(x,y):return sgn*det(x,y)
    S=w(edges[0],edges[1])
    dS=w(vel[0],edges[1])+w(edges[0],vel[1])
    ddS=w(force[0],edges[1])+2*w(vel[0],vel[1])+w(edges[0],force[1])
    p=[w(x,v) for x,v in zip(edges,vel)]
    dp=[w(x,h) for x,h in zip(edges,force)]
    dd=[2*dot(x,v) for x,v in zip(edges,vel)]
    d2=[2*(dot(x,h)+norm(v)) for x,h,v in zip(edges,force,vel)]
    f=[G//a**3 for a in ls]
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        assert dp[i]==m[i]*S*(f[j]-f[k])
        ds=dd[j]-dd[k]
        assert S*ds-dS*(d[j]-d[k])==-(d[j]+d[k])*p[i]+d[i]*(p[j]+p[k])
        R=w(edges[k],vel[i])
        dR=w(vel[k],vel[i])+w(edges[k],force[i])
        assert S*dR-R*dS==-((m[j]+m[k])*f[i]+m[i]*f[j])*S*S+p[i]*p[k]-R*R
        assert norm(edges[i])*norm(vel[i])==p[i]*p[i]+dot(edges[i],vel[i])**2
        cases['cyclic tests']+=1
        if p[i]*p[k]:cases['opposite Riccati sign rejected']+=1
        if dp[i]:cases['reversed torque rejected']+=1
        if dS*(d[j]-d[k]):cases['dropped area term rejected']+=1
        if p[i] and d[k]:cases['omitted squared side rejected']+=1
        if not any(vel[jj]!=(0,0) for jj in range(3)) and d[j]==d[k]:
            assert d2[j]-d2[k]==(m[k]-m[j])*d[i]*(f[i]-f[j])
            cases['rest curvature']+=1
    if S and d[0]<d[2]<d[1] and m[2]>=max(m[:2]):
        assert min(-dp[0],-dp[1],dp[1]+dp[2],dp[0]+dp[2])>0
        cases['strict cone torques']+=1
        if min(-p[0],-p[1],p[1]+p[2],p[0]+p[2])>0:
            assert S*(dd[1]-dd[2])-dS*(d[1]-d[2])>0
            assert S*(dd[2]-dd[0])-dS*(d[2]-d[0])>0
            cases['interior velocity tests']+=1
    if S==0:
        cases['alignment tests']+=1
    cases['states']+=1
    if sgn<0:cases['negative orientation']+=1
if __name__=='__main__':
    for a,h in [(3,4),(4,3),(5,12),(8,15),(15,8),(20,21),(21,20)]:
        for raw in [((0,0),(a,0),(0,h)),((-a,0),(a,0),(0,h)),((-a,0),(a,0),(0,0))]:
            for Q in permutations(raw):
                for m in product((1,2,7),repeat=3):
                    for k in range(3):
                        V=[(rng.randrange(-10,11),rng.randrange(-10,11)) for j in range(3)] if k else [(0,0)]*3
                        test(Q,V,m)
    assert min(cases.values())>0
    print(json.dumps(cases,indent=2,sort_keys=True))

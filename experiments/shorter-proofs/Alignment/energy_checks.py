"""Independent controls for the absolute-frame energy argument and the two ties.

Integer positions and velocities, no integration or generated Lean input.
Choosing G a multiple of each length cubed makes every force exact.
"""
from itertools import permutations, product
from collections import Counter
from math import isqrt, lcm
from random import Random
import json

def delta(a, b):
    return (a[0]-b[0], a[1]-b[1])
def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]
def sq(a):
    return dot(a, a)
def mul(k, a):
    return k*a[0], k*a[1]
def add(a, b):
    return a[0]+b[0], a[1]+b[1]
def wedge(a, b):
    return a[0]*b[1]-a[1]*b[0]

def test():
    count=Counter()
    rng=Random(4815162342)
    mset=(1,2,3,17)
    for a,h in [(3,4),(4,3),(5,12),(12,5),(7,24),(24,7)]:
        for q in permutations(((-a,0),(a,0),(0,h))):
            # Arbitrary translation and reflection.
            q=[(5+x,7-y) for x,y in q]
            for m in product(mset,repeat=3):
                n=[(1,2),(2,0),(0,1)]
                length=[isqrt(sq(delta(q[j],q[i]))) for i,j in n]
                G=lcm(*length)**3
                acc=[(0,0)]*3
                for i,j in n:
                    dr=delta(q[j],q[i])
                    r=isqrt(sq(dr))
                    assert r>0 and r*r==sq(dr) and G%r**3==0
                    b=mul(G//r**3,dr)
                    acc[i]=add(acc[i],mul(m[j],b))
                    acc[j]=delta(acc[j],mul(m[i],b))
                if length[1]==length[2] and length[0]<length[2]:
                    def dd(i,j):
                        return 2*dot(delta(q[i],q[j]),delta(acc[i],acc[j]))
                    z=dd(0,2)-dd(0,1)
                    assert (z>0)-(z<0)==(m[2]>m[1])-(m[2]<m[1])
                    count['first gap at rest at zero']+=1
                if length[0]==length[2] and length[0]<length[1]:
                    z=2*(dot(delta(q[1],q[0]),delta(acc[1],acc[0]))-
                         dot(delta(q[2],q[1]),delta(acc[2],acc[1])))
                    assert (z>0)-(z<0)==(m[2]>m[0])-(m[2]<m[0])
                    count['second gap at rest at zero']+=1
                for k in range(5):
                    v=[(rng.randint(-21,21),rng.randint(-17,17)) for _ in range(3)]
                    if k==0:v=[(0,0)]*3
                    if k==1:v=[(0,0),(-m[2],-3*m[2]),(m[1],3*m[1])]
                    twice=sum(m[i]*sq(v[i]) for i in range(3))
                    work=sum(m[i]*dot(v[i],acc[i]) for i in range(3))
                    derivative=sum(-m[i]*m[j]*(G//r**3)*dot(delta(q[j],q[i]),delta(v[j],v[i]))
                                   for (i,j),r in zip(n,length))
                    assert work==derivative
                    if work:count['opposite work sign rejected']+=1
                    assert min(m)*max(map(sq,v))<=twice
                    count['work and maximum speed']+=1
                    for i,j in n:
                        w=m[i]+m[j]
                        p=add(mul(m[i],v[i]),mul(m[j],v[j]))
                        d=delta(v[i],v[j])
                        assert m[i]*m[j]*sq(d)+sq(p)==w*(m[i]*sq(v[i])+m[j]*sq(v[j]))
                        assert m[i]*m[j]*sq(d)<=w*twice
                        if m[i]*m[j]*sq(d)>0 and m[i]*m[j]*sq(d)==w*twice:
                            count['nonzero equality in pair estimate']+=1
                            assert m[i]*m[j]*sq(d)>(w-1)*twice
                        count['reduced mass identities']+=1
                        x=delta(q[i],q[j])
                        assert m[i]*m[j]*wedge(x,d)**2<=sq(x)*w*twice
    assert min(count.values())>0 and len(count)==6
    return count
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled")
    print(json.dumps(test(),sort_keys=True,indent=2))

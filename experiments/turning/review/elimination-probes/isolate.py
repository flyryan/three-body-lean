from gg import *
from fractions import Fraction as Q
from math import comb
import json
def transform(p,a,b,c=1):
    # coefficients after r=(a+bX)/(c+cX).
    n=p.degree()
    x=Poly([a,b]);y=Poly([c,c])
    return sum((x**i*(y**(n-i))*v for i,v in enumerate(p)),Poly([]))
def variations(p):
    l=[a>0 for a in p if a]
    return sum(x!=y for x,y in zip(l,l[1:]))
def isolate(p,bound=2,precision=105):
    assert p[0]!=0 and p(bound)!=0
    # recursive dyadic cells. Both endpoints nonroots, apart from exact midpoint roots.
    def solve(a,b,c,f):
        n=variations(f)
        if not n:return []
        if n==1:
            l=a;r=b;s=c
            x,y=int(p.degree()),0
            def sign(v,w):
                return sum((a*v**i*w**(x-i) for i,a in enumerate(p)),fmpz(0))
            def eval_sign(v,w):
                z=0
                q=1
                for a in reversed(coef):
                    z=z*v+a*q
                    q*=w
                return z
            # bisect only on a strict sign bracket
            coef=list(map(int,p))
            fa=eval_sign(l,s);fb=eval_sign(r,s)
            if fa*fb<0:
                while s < 1<<precision:
                    mid=l+r;l*=2;r*=2;s*=2
                    fc=eval_sign(mid,s)
                    if not fc:return [(mid,mid,s)]
                    if fa*fc<0:r=mid;fb=fc
                    else:l=mid;fa=fc
                return [(l,r,s)]
        m=a+b
        left=transform(p,2*a,m,2*c);right=transform(p,m,2*b,2*c)
        exact=[(m,m,2*c)] if right[0]==0 else []
        assert variations(left)+variations(right)+len(exact)<=n
        return solve(2*a,m,2*c,left)+exact+solve(m,2*b,2*c,right)
    return solve(0,bound,1,transform(p,0,bound))
if __name__=='__main__':
    import glob
    root={}
    for f in sorted(glob.glob('mult*.hex')):
        x=read(f)
        if not variations(x):continue
        a=isolate(x)
        print(f,info(x),len(a),[round(i/n,10) for i,j,n in a],flush=True)
        root[f]=a
    Path('isolation.json').write_text(json.dumps(root,indent=1)+'\n')

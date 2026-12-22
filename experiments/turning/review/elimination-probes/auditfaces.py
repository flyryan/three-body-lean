from norms2 import Zpoly,fmt
from flint import fmpz_poly as Poly,fmpq, fmpz, fmpz_mpoly_ctx
import json,math
from pathlib import Path
out=fmpz_mpoly_ctx.get(['r','z'])
r,z=out.gens()
def collapse(p,side):
    if side in (1,2):
        t=Zpoly(p)
        n=int(t.degrees()[1])
        return sum((r**int(i)*z**int(l)*a*(1 if side==1 else r**(2*int(j))*(r+2)**(2*(n-int(j)))) for (i,j,l),a in t.to_dict().items()),r*0)
    w=[(i,k,a,b) for i,j,k,a,b in json.load(open(p+'.json'))[0] if not j]
    L=math.lcm(*(b for i,k,a,b in w))
    m=min(k for i,k,a,b in w)
    assert all((k-m)%2==0 for i,k,a,b in w)
    print('removed h^',m)
    return out.from_dict({(i,(k-m)//2):a*(L//b) for i,k,a,b in w})
def uni(f):
    assert f and f.degrees()[1]==0
    a=[0]*(int(f.degrees()[0])+1)
    for (i,j),c in f.to_dict().items():a[int(i)]=c
    return Poly(a)
def primitive(f):
    return f//f.content()

from norms2 import load,B
from math import prod
def nonnegative(c):
    return c and all(v>=0 for v in c)
def coefficients(a):
    return list(a.to_dict().values())
def verify_proj():
    # The raw z resultants and primitive factors are both checked; no claim of irreducibility needed.
    g=Zpoly('G')
    assert g.degrees()[2]==2
    R,V,_=B.gens()
    for name,exps in [('J9',[1,3,6,6,8,8,8,9]),('linear',[1,4,6,6,8,8,8,12]),
                      ('J11',[1,5,9,9,12,12,12,13]),('rigid',[]),('critical',[])]:
        raw=load(name)
        assert raw==g.resultant(Zpoly(name),2) and raw
        if exps:
            factors=[load('%s-%d'%(name,i)) for i in range(8)]
            assert factors[1]==V and factors[4]==V-1 and factors[5]==(R+2)**2*V-R**2
            for i in (2,3,6,7):
                a=factors[i]
                assert a.degrees()[1:]==(0,0) and nonnegative(coefficients(a))
            q=prod(a**n for a,n in zip(factors,exps))
            k=raw.leading_coefficient()//q.leading_coefficient()
            assert k and k*q==raw
            print('PASS factorization',name,fmt(factors[0]),flush=True)
        else:print('PASS additional',name,fmt(raw),flush=True)
    assert load('linear-0')==load('J10-1')
def verify_edge():
    R=Poly([0,1])
    for side in [0,1,2]:
        g,p,j,k,l=[collapse(n,side) for n in ['G','P','J9','linear','J11']]
        if not side:
            roots=primitive(uni(g))
            m=roots.gcd(uni(j.resultant(k,1)))
            assert roots.degree()==15 and m.degree()==0
            print('PASS t=0, saturate by h only and eliminate h^2',flush=True)
            continue
        common=g.gcd(p)
        assert common.degrees()[1]==1 and not p%common
        line=g//common
        assert g==line*common and line.degrees()[1]==1
        f=[primitive(uni(line.resultant(e,1))) for e in [j,k,l]]
        m=f[0].gcd(f[1]).gcd(f[2])
        assert m
        if side==2:
            assert m.degree()==179 and nonnegative(list(m))
            print('PASS inner equality',m.degree(),flush=True)
        else:
            assert m.degree()==128
            q=uni(line.resultant(p,1))
            L=q.gcd(m)
            assert L.degree()==15 and m==(R+1)**4*(R+2)**4*L**8
            # 2^15 (1+x)^15 L(3x/(2+2x)), hence strict for 0 <= r <= 3/2.
            u=sum((a*(3*R)**i*(2+2*R)**(15-i) for i,a in enumerate(L)),Poly([]))
            assert u.degree()==15 and all(a<0 for a in u)
            print('PASS outer equality r through 3/2. L(3/2)=',L(fmpq(3,2)),flush=True)
    s=json.load(open('sites.json'))
    def w(q):return Poly(q[::-1])
    a,b=[w(q) for q in s['m1']]
    c,d=[w(q) for q in s['b1']]
    E,F=w(s['G']['30']),w(s['G']['32'])
    assert all(nonnegative(list(q)) for q in [b,c,d,a,F,w(s['den'])])
    L=-E*c**2*b**2-F*a**2*d**2
    assert L.degree()==51 and nonnegative(list(L))
    print('PASS projective direction at infinity, negative after physical height bound',flush=True)
if __name__=='__main__':
    verify_proj()
    verify_edge()

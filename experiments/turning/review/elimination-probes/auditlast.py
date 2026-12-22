from gg import read,info,Poly
from flint import nmod_poly
from pathlib import Path
import json
def load(key):
    v=json.load(open('../mirror01/rot-'+key+'.json'))
    u=max(z[0] for z in v);w=max(z[1] for z in v)
    t=[[0]*(u+1) for _ in range(w+1)]
    for i,j,k,z in v:
        assert k==0;t[j][i]=z
    return t
from flint import fmpz,fmpq_poly as QQ
from functools import cache
from math import prod
import sys
R=Poly([0,1]);one=Poly([1])
def positive(f):
    return all(a>=0 for a in f) and f.degree()>=0
def integer_verify():
    g=read("common.hex")
    assert g.degree()==2524
    factors={j:read("mult%d.hex"%j) for j in (1,4,7,8,23,42,62,64,685)}
    assert prod(q**j for j,q in factors.items())==g
    assert all(positive(factors[j]) for j in (7,23,42,62,64,685))
    split=[read("part4x%d.hex"%j) for j in range(4)]
    assert prod(split)==factors[4] and positive(split[0]) and positive(split[2])
    keep=[factors[1],split[3],factors[8],split[1]]
    assert [v.degree() for v in keep]==[171,220,15,14]
    print("PASS exact product and nonnegative factors",flush=True)
    return keep
def peel(ff,M,n,u):
    # Exact rational polynomial remainders, ensuring the divisions make sense in characteristic zero.
    T=QQ(M);X=QQ(R);V=QQ(u)
    xx=[QQ(a)%T for a in ff]
    if u:xx=[a*(X+2)**(2*(len(xx)-1-j))%T for j,a in enumerate(xx)]
    for k in range(n):
        q=[]
        for x in reversed(xx[1:]):
            q.append((x+(q[-1]*V if q else 0))%T)
        assert (xx[0]+V*q[-1])%T==QQ([])
        xx=q[::-1]
    assert xx[0] and xx[-1]
    return xx
def make(M):
    L=['J9-0','linear-0','J11-0','rigid','critical']
    if M.degree() in [14,15]:
        return [(tag,peel(load(tag),M,i,R**2 if M.degree()==14 else R*0)) for tag,i in zip(L,[2,2,3])]
    return [(tag,[QQ(row) for row in load(tag)]) for tag in L]
def trim(u):
    while u and not u[-1]:u.pop()
    return u
def reduce(u,f):return trim([x%f for x in u])
class Split(Exception):pass
def inv(y,f):
    a,b,c=y.xgcd(f)
    if a.degree()>0:raise Split(a)
    assert (y*b)%f==I
    return b
def rem(x,y,f):
    if not y:raise ZeroDivisionError
    k=inv(y[-1],f)
    r=list(x)
    while len(r)>=len(y):
        n=len(r)-len(y)
        s=(r[-1]*k)%f
        for j,v in enumerate(y):r[j+n]=(r[j+n]-s*v)%f
        assert not r[-1]
        trim(r)
    return r
def gcd(x,y,f):
    while y:x,y=y,rem(x,y,f)
    if not x:return []
    k=inv(x[-1],f)
    return [(w*k)%f for w in x]

def soluble(M,forms,p0):
    global I,p
    p=p0
    assert fmpz(p).is_prime()
    I=nmod_poly([1],p)
    f=nmod_poly([int(a)%p for a in M],p)
    assert f.degree()==M.degree() and f.gcd(f.derivative()).degree()==0
    def to_mod(row):
        # Denominators from reduction divide powers of lc(M).
        return nmod_poly([int(c.p)*pow(int(c.q),-1,p)%p for c in row],p)%f
    h=[]
    chain=[]
    for tag,system in forms:
        w=[to_mod(row) for row in system]
        if not chain:
            assert w[-1].gcd(f)==I
            assert (w[-1]*inv(w[-1],f))%f==I
            # Leading term a unit modulo M. The quotient by M and the first form
            # is finite over the localization at p, so reduction can certify emptiness.
        h=gcd(h,trim(w),f)
        chain.append(len(h)-1)
        if len(h)==1:break
    assert h==[I] and chain=={171:[23,1,1,0],220:[23,2,2,2,0],15:[21,0],14:[21,0]}[M.degree()]
    print("PASS",p,M.degree(),chain,flush=True)
if __name__=='__main__':
    cand=integer_verify()
    for M in cand:
        forms=make(M)
        for p0 in [1000003,1000033,1000037]:
            soluble(M,forms,p0)

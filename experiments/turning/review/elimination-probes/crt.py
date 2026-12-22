"""Exact CRT by a balanced tree, with two unused checks and integer Sylvester values."""
from flint import fmpz,fmpz_poly,fmpz_mat
import json,sys,hashlib
from math import factorial,prod
from pathlib import Path
from time import monotonic as clock
from array import array
d=json.load(open('full.json'))
n=d['n']
pr=d['primes']
k=d['crt']
A,B=[json.load(open(i)) for i in d['pair']]
da=max(z[1] for z in A); db=max(z[1] for z in B)
assert max(z[0] for z in A)*db+max(z[0] for z in B)*da==d['bound']<n
sa,sb=[sum(abs(v) for i,j,l,v in q) for q in (A,B)]
cap=factorial(da+db)*sa**db*sb**da
assert 2*cap<prod(pr[:k]) and k+2==len(set(pr))==len(pr)
assert all(fmpz(p).is_prime() for p in pr)
assert sys.byteorder=='little' and hashlib.sha256(Path('full.bin').read_bytes()).hexdigest()==d['sha256']
a=array('I')
a.fromfile(open('full.bin','rb'),n*len(pr))
degree=max(x[1] for x in d['checks'])
for j,p in enumerate(pr):
    assert max(a[n*j:n*(j+1)])<p and not any(a[n*j+degree+1:n*(j+1)])
def transform(l,r):
    if r-l==1:return pr[l],a[n*l:n*l+degree+1]
    j=(l+r)//2
    m,x=transform(l,j);p,y=transform(j,r)
    h=pow(m,-1,p)
    if m.bit_length()>1300:
        g,z,b=map(fmpz,(h,p,m))
        return m*p,[u+b*(((v-u)*g)%z) for u,v in zip(x,y)]
    return m*p,[u+m*(((v-u)*h)%p) for u,v in zip(x,y)]
def exact(u):
    def row(A,deg):
        result=[0]*(deg+1)
        for i,j,k,c in A:result[deg-j]+=c*u**i
        return result
    x,y=row(A,da),row(B,db)
    rows=[[0]*i+x+[0]*(db-i-1) for i in range(db)]+[[0]*i+y+[0]*(da-i-1) for i in range(da)]
    return fmpz_mat(rows).det()
start=clock()
m,y=transform(0,k)
m=fmpz(m)
v=[x-m if x>m//2 else x for x in y]
assert max(map(abs,v))<=cap
print('reconstructed',degree,round(clock()-start,3),'s, max bits',max(int(x).bit_length() for x in v),flush=True)
for j in [k,k+1]:
    assert all(x%pr[j]==z for x,z in zip(v,a[n*j:n*j+degree+1]))
print('holdout coefficients',len(v)*2,'pass',flush=True)
F=fmpz_poly(v)
for i in [0,1,-1,2,-2,3,-5,13]:
    y=F(i)
    assert y==exact(i)
    print(i,int(y).bit_length(),'bits',flush=True)
def save(name,q):
    y=('\n'.join(hex(int(c)) for c in q)+'\n').encode('ascii')
    Path(name).write_bytes(y)
    print('saved',name,len(y),hashlib.sha256(y).hexdigest(),flush=True)
print('integer controls complete',round(clock()-start,3),'s',flush=True)
save('exact.hex',F)
g=F.content()
print('content bits',int(g).bit_length(),flush=True)
f=F//g
a=[1 if c>0 else -1 for c in f if c]
print('Descartes positive',sum(x!=y for x,y in zip(a,a[1:])),flush=True)
save('primitive.hex',f)

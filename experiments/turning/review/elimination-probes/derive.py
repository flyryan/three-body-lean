"""Exact trivariate elimination on the reversal line by cleared moments."""
from flint import fmpq_mpoly_ctx,fmpq,ctx
from functools import cache
from math import prod
from pathlib import Path
import time,json,sys
ctx.threads=1
B=fmpq_mpoly_ctx.get(['r','t','h'])
r0,t0,h0=B.gens()
o=r0*0
unit=o+1
def make(x):return x if isinstance(x,Rat) else Rat(x+o)
class Rat:
    __slots__='n','d'
    def __init__(self,a,b=unit):
        if not a:self.n,self.d=o,unit;return
        if b==unit:self.n,self.d=a,b;return
        if not b:raise ZeroDivisionError()
        c=a.gcd(b)
        d=b/c
        z=d.leading_coefficient()
        self.n,self.d=(a/c)/z,d/z
    def __add__(self,y):
        y=make(y)
        if not self.n:return y
        if not y.n:return self
        if self.d==y.d:return Rat(self.n+y.n,self.d)
        d=self.d.gcd(y.d)
        return Rat(self.n*(y.d/d)+y.n*(self.d/d),self.d*(y.d/d))
    __radd__=__add__
    def __mul__(self,y):
        y=make(y)
        if not self.n or not y.n:return Z
        return Rat(self.n*y.n,self.d*y.d)
    __rmul__=__mul__
    def __neg__(self):return Rat(-self.n,self.d)
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return (-self)+y
    def __truediv__(self,y):
        y=make(y)
        return Rat(self.n*y.d,self.d*y.n)
    def __rtruediv__(self,y):return make(y)/self
    def __pow__(self,k):
        if k<0:return Rat(self.d**(-k),self.n**(-k))
        return Rat(self.n**k,self.d**k)
    def __bool__(self):return bool(self.n)
    def brief(self):
        return (tuple(map(int,self.n.degrees())),len(self.n),tuple(map(int,self.d.degrees())),len(self.d))
def poly(coeffs):
    return sum(a*r0**(len(coeffs)-1-j) for j,a in enumerate(coeffs))
Z,O,r,t,h=map(Rat,(o,unit,r0,t0,h0))
e=t/r
u=1+r;v=2+r
X=(Z,O,u,v)
T=(Z,e,1+e,O)
E=(Z,O,O,Z)
s=json.loads(Path('sites.json').read_text())
def ratio(k):
    x,y=s[k]
    return Rat(poly(x),poly(y))
def expected(k):
    return sum(make(poly(cs))*e**int(i)*h**int(j) for (i,j),cs in s[k].items())/make(poly(s['den' if k=='G' else k+'den']))
m0,b0,m1,b1=map(ratio,['m0','b0','m1','b1'])
m=[m0+h*b0,m1+h*b1,m1-h*b1,m0-h*b0]
@cache
def moment(i,j):
    U=[Z,Z,Z,Z]
    for k in range(4):
        for l in range(k+1,4):
            d=X[l]-X[k]
            a=(T[l]-T[k])**i*(E[l]-E[k])**j/d**(i+j+2)
            U[k]+=a*m[l]
            U[l]-=a*m[k]
    x,y,z=(b-a for a,b in zip(U,U[1:]))
    k=(x+z)/2
    b=y-r*k
    return k,b,(x-z)/2-e*b
U,V,P=moment(1,0)
K=moment(2,0)[2]
assert not (P-expected('P')) and not (K-expected('K'))
d=P
p=-K/2
alpha=d*U-p
@cache
def base(i,j):
    if i+j==0:return -O,Z,Z
    x,y,z=moment(i,j)
    return d**(i+2*j)*x,d**(i+2*j-1)*y,(O if i==1 and j==0 else d**(i+2*j-2)*z)
@cache
def read(i,j,a,b,k):
    if i:return p*read(i-1,j,a,b,k)+read(i-1,j,a+1,b,k)
    if j:return alpha*read(i,j-1,a,b,k)+V*read(i,j-1,a+1,b,k)+read(i,j-1,a,b+1,k)
    return base(a,b)[k]
@cache
def form(i,j):
    x,y,z=(read(i,j,0,0,k) for k in range(3))
    b=y-V*z
    return x-p*b-alpha*z,b,z
src=json.loads(Path('rows.json').read_text())
@cache
def mono(z):
    if z=='r' or z=='w':return O
    return form(*map(int,z[1:]))['XYZ'.index(z[0])]
@cache
def val(n,rr,ww):
    return sum((prod(mono(k) for k in keys)*fmpq(a,b) for a,b,keys in src[str(n)]
        if keys.count('r')==rr and keys.count('w')==ww),Z)
start=time.monotonic()
def emit(k,z):
    assert z.d.degrees()[1:]==(0,0) and min(z.d.to_dict().values())>0
    print(k,z.brief(),round(time.monotonic()-start,3),flush=True)
    def encode(p):
        return [[int(i),int(j),int(l),int(c.p),int(c.q)] for (i,j,l),c in p.to_dict().items()]
    Path(k+'.json').write_text(json.dumps([encode(z.n),encode(z.d)],separators=(',',':'))+'\n')
def main():
    G=val(6,0,0)
    exp=expected('G')
    assert not (G*960+exp), (G/exp).brief()
    controls={'G':G,'P':P,'K':K,'H':val(7,1,0),'B':val(7,0,0),'D':val(8,0,1)}
    for name,z in controls.items():emit(name,z)
    H,B,D=controls['H'],controls['B'],controls['D']
    assert not (D+form(2,0)[1]/480+G*fmpq(11,14))
    V=val(8,0,0)*H-val(8,1,0)*B
    emit('V',V)
    for n in (9,10):
        if n==9:W=O
        else:W=D
        x=val(n,0,0)*H**2-val(n,1,0)*B*H+val(n,2,0)*B**2
        y=val(n,0,1)*H-val(n,1,1)*B
        z=val(n,0,2)
        F=W*(D*x-V*y)+z*V**2
        emit('J'+str(n),F)
        if n==9:S=F
        else:emit('combined',F+8*D*S)
if __name__=='__main__':main()

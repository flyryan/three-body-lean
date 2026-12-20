"""Integral identities eliminating one variable and a modular last step.
Untrusted generator.  All identities are checked separately in Lean."""
from flint import fmpz_poly as Z, nmod_poly as Zp
from math import gcd
from tables import qgrid,compact,lean,slanted

def grid(a):return [list(map(int,v)) or [0] for v in a]
def arr(a,i,j):
    b,d=qgrid(a,i,j)
    assert d==1
    return list(map(Z,b))
def div(a,b):
    q,r=divmod(a,b)
    assert not r
    return q

def pair(f,g):
    """Fraction-free solution of the polynomial Bezout matrix."""
    m,n=len(f)-1,len(g)-1
    size=n+m
    if not size:raise ValueError()
    zero,one=Z(),Z([1])
    a=[[(f[i-j] if 0<=i-j<=m else zero) for j in range(n)]+
       [(g[i-j] if 0<=i-j<=n else zero) for j in range(m)]+[one if i==0 else zero]
       for i in range(size)]
    den=one
    for k in range(size):
        if not a[k][k]:
            j=next(i for i in range(k+1,size) if a[i][k])
            a[j],a[k]=a[k],a[j]
        for i in range(k+1,size):
            for j in range(k+1,size+1):
                a[i][j]=div(a[i][j]*a[k][k]-a[i][k]*a[k][j],den)
        den=a[k][k]
    x=[zero]*size
    for i in reversed(range(size)):
        x[i]=div(a[i][-1]*den-sum((a[i][j]*x[j] for j in range(i+1,size)),zero),a[i][i])
    rem=[zero]*size
    for b,c in [(x[:n],f),(x[n:],g)]:
        for i,u in enumerate(b):
            for j,v in enumerate(c):
                rem[i+j]+=u*v
    assert rem==[den]+[zero]*(size-1)
    content=gcd(*(int(b.content()) for b in x+[den]))
    scale=Z([content])
    x=[div(u,scale) for u in x]
    return x[:n],x[n:],div(den,scale)

def primitive(f):
    d=int(f.content())
    return div(f,Z([d])),d
def inverse(a,b):
    for p in [101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]:
        F,G=[Zp([int(x)%p for x in f],p) for f in (a,b)]
        if F.degree()!=a.degree() or G.degree()!=b.degree():continue
        d,x,y=F.xgcd(G)
        if d.degree()!=0:continue
        u,v=[Z([int(x) for x in f]) for f in (x,y)]
        c=div(a*u+b*v-1,Z([p]))
        return p,u,v,c
    raise ValueError("No good prime")
def bits(a): return sum(abs(int(c)) for c in a)
def weight(a):return sum(bits(v) for v in a)
def dual(F,U,V,i,j,factor,name):
    a=arr(F,i,j)
    z=[]
    decl=[]
    for k,g in enumerate([arr(U,i,j),arr(V,i,j)]):
        x,y,h=pair(a,g)
        r,d=primitive(div(h,factor))
        z.append(r)
        for label,tt in zip(('left','right','elim'),[grid(x),grid(y),list(map(int,r))]):
            decl.append(f'def {label}{k} : '+('Grid' if label!='elim' else 'Seq')+f' :=\n  {compact(tt)}\n')
        decl.append(f'def cont{k} : ℤ := {d}\n')
        print(name,k,"radix",max(len(a)+len(x),len(g)+len(y))+1,"need bits",
          (weight(x)*weight(a)+weight(y)*weight(g)+d*bits(factor)*bits(r)).bit_length(),
          "deg",r.degree(),"lead",int(r.leading_coefficient()).bit_length(),"content bits",int(d).bit_length(),flush=True)
    p,u,v,c=inverse(*z)
    print(name,"prime",p,"need bits",(bits(u)*bits(z[0])+bits(v)*bits(z[1])+p*bits(c)+1).bit_length())
    for label,x in zip(('mu','mv','mc'),[u,v,c]):
        decl.append(f'def {label} : Seq :=\n  {compact(list(map(int,x)))}\n')
    return '\n'.join(decl)

def angle():
    _,_,g,_=slanted()
    s=dual(g[8],g[9],g[10],3,0,Z([66,-203,85])**12,"angle")
    lean("InclinedDual","Horner","Inclined",s)

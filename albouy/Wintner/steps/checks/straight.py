"""Integer tables for the zero-shear branch. The wire data represent
a'=84 P a, w'=(84 P)^2 w, delta=84 P, pitch=−J, tip=84 P t.
Rational inputs are unnecessary: equations are identified by polynomials."""
from tables import *
from eliminate import P,J,gap
from bezout import dual,arr
from flint import fmpz_poly as Z
parts=((0,0),(1,0),(0,1),(2,0),(1,1),(0,2))
def component(v,i,j):
    b={}
    for k,c in v.to_dict().items():
        if k[3]==2*i and k[2]==j:
            b[k[:2]+(0,0)+k[4:]]=c
    return C.from_dict(b)

def split():
    K=84*P
    fac={6:-fmpq(343,10),7:-fmpq(343,7200),8:fmpq(49,172800),9:fmpq(49,74649600),10:-fmpq(7,2687385600)}
    data={}
    for n,j in expand(8,B=zero).items():
        if n<6:continue
        c=1 if n%2 else 2
        h=j/m**c
        h=sum(v*t**it*(-J)**ip*z**iz*m**im*r**ir*K**(n-1-c-ip-2*iz-im) for (it,ip,iz,im,_,ir),v in h.to_dict().items())
        h=h/(fac[n]*P**3)
        out=[component(h,i,k) for i,k in parts]
        assert all(not x or qgrid(x,0,5)[1]==1 for x in out)
        assert sum(x*m**(2*i)*z**k for x,(i,k) in zip(out,parts))==h
        data[n]=out
    return data
def name(n,k):
    a,b=parts[k]
    return 'j'+str(n)+'v'+str(a)+str(b)
def first(d):
    entries=[]
    for n,a in d.items():
        entries.extend(decl(name(n,k),v,0,5) for k,v in enumerate(a) if v)
    lean("LevelTable","Horner","Level",'\n'.join(entries))
def refined(d):
    g=d[6][0]
    A,B=d[7][:2]
    M,X=-A,B
    U,V,Y=d[8][:3]
    N=-(U*X+V*M)
    # New denominator X*Y for both previously unknown quantities.
    u,v=M*Y,X*Y
    def quad(a):
        p,q,r,s,j,k=a
        return p*v**2+(u*(q*v+u*s)+N*((r*v+u*j)+N*k))
    a,b=quad(d[9]),quad(d[10])
    def scaled(h):
        c,entries=h.factor()
        assert len(entries)==1 and entries[0][1]==1
        return entries[0][0],int(c)
    a,c=scaled(a/Y)
    b,r=scaled(b)
    return g,M,X,N,Y,a,b,c,r

def all_tables():
    d=split()
    first(d)
    g,M,X,N,Y,a,b,c,rn=refined(d)
    print("scalars",c,rn)
    s=decl("lifted",N,0,5)+"\n"+decl("pen",a,0,5)+"\n"+decl("last",b,0,5)
    s+=f"\ndef penScalar : ℤ := {c}\ndef lastScalar : ℤ := {rn}\n"
    lean("LevelLast","Horner","Level",s)
    L=Z([0,-1,1])*Z([63,22])*Z([22,63])
    data=dual(g,a,b,0,5,Z([1,1])*L**8,"Both")
    pref="set_option maxRecDepth 12000\nset_option maxHeartbeats 3200000\n\n"
    u,v=data.split("def left1",1)
    lean("LevelBothFirst","Horner","Level.Both",pref+u)
    lean("LevelBothTable","LevelBothFirst","Level.Both",pref+"def left1"+v)
    # Equal end masses. Keep the offset variable. Only its value t=1 survives.
    from bezout import inverse
    j=Z([sum(row) for row in qgrid(a,0,5)[0]])
    reduced=Z([sum(row) for row in qgrid(g,0,5)[0]])
    gc,rem=divmod(reduced,Z([-1,1]))
    assert not rem
    prime,l,p,q=inverse(gc,j)
    print('same',prime,'degree',j.degree())
    body=[]
    for title,coeff in zip(('low','high','mu','mv','mc'),[gc,j,l,p,q]):
        body.append('def '+title+' : Seq :=\\n  '.replace('\\n','\n')+compact(list(map(int,coeff)))+'\n')
    lean("LevelEqualTable","Horner","Level.Equal",'\n'.join(body))

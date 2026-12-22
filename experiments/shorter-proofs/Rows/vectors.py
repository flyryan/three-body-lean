"""Independent exact control for the ten inner products at a contact.

Work with X(0), Y(0), and [u^3]Y as three *formal vectors*. Their Gram
matrix can be singular. This calculation does not divide by its determinant.
Compute the vector series from the two second-order force equations before
taking inner products. No scalar update, polynomial solver or real samples.
"""
from fractions import Fraction as Q
from math import prod,comb
from collections import defaultdict

letters='z A F G J b k h g'.split()
one=(0,)*len(letters)
class Poly:
    def __init__(self,a):
        self.d=a if isinstance(a,dict) else ({one:Q(a)} if a else {})
    def __eq__(self,b):return self.d==P(b).d
    def __neg__(self):return Poly({m:-a for m,a in self.d.items()})
    def __add__(self,b):
        q=self.d.copy()
        for m,v in P(b).d.items():
            x=q.get(m,0)+v
            if x:q[m]=x
            elif m in q:del q[m]
        return Poly(q)
    __radd__=__add__
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return b+(-self)
    def __mul__(self,b):
        b=P(b)
        if not b.d or not self.d:return ZERO
        if b.d==UNIT.d:return self
        if self.d==UNIT.d:return b
        q={}
        for i,a in self.d.items():
            for j,c in b.d.items():
                m=tuple(x+y for x,y in zip(i,j))
                q[m]=q.get(m,0)+a*c
        return Poly({m:v for m,v in q.items() if v})
    __rmul__=__mul__
    def __truediv__(self,b):
        assert isinstance(b,(int,Q)) and b
        return Poly({m:a/b for m,a in self.d.items()})
    def __pow__(self,n):
        assert type(n) is int and 0<=n<50
        return prod([self]*n,start=UNIT)

def P(a):return a if isinstance(a,Poly) else Poly(a)
ZERO=Poly(0);UNIT=Poly(1)
z,A,F,G,J,b,k,h,g=[Poly({tuple(int(i==j) for i in range(9)):Q(1)}) for j in range(9)]
c=1-b
# Use the physical scales b,c,k,h,g before substitution, not the combinations
# used in the closed formulas. The first two vectors both have length one.
matrix=[[UNIT,z,F/3],[z,UNIT,G/3],[F/3,G/3,J/9]]
U=(UNIT,ZERO,ZERO); V=(ZERO,UNIT,ZERO); W=(ZERO,ZERO,UNIT)
nil=(ZERO,)*3
def dot(x,y):
    return sum((x[i]*y[j]*matrix[i][j] for i in range(3) for j in range(3)),start=ZERO)
def lin(*terms):
    return tuple(sum((s*v[i] for s,v in terms),start=ZERO) for i in range(3))
def value(s,n):return s[n] if 0<=n<len(s) else ZERO
def vec(s,n):return s[n] if 0<=n<len(s) else nil
def coeff(x,y,n):
    return sum((dot(vec(x,i),vec(y,n-i)) for i in range(n+1)),start=ZERO)
def product(a,x,n):
    return lin(*[(a[i],x[n-i]) for i in range(1,n+1) if a[i].d])

class Inverse:
    """Power (1+w)^(-3/2) by the binomial theorem, w(0)=0."""
    def __init__(self):
        self.power=[[UNIT]]
        self.series=[UNIT]
    def append(self,w):
        n=len(self.series)
        col=[ZERO,w]
        u=Q(-3,2)
        y=w*u
        for r in range(2,n+1):
            col.append(sum((self.power[i][1]*self.power[n-i][r-1] for i in range(1,n-r+2)),start=ZERO))
            u*=Q(-2*r-1,2*r)
            y+=col[-1]*u
        self.power.append(col)
        self.series.append(y)
    def correct(self,w):
        self.power[-1][1]+=w
        self.series[-1]-=w*Q(3,2)

def derive():
    X=[U]; Y=[V]; L=[V]; R=[V]
    p,q,s=Inverse(),Inverse(),Inverse()
    core=[ZERO];tilt=[ZERO];outer=[ZERO];recoil=[ZERO]
    x2=16
    for n in range(1,21):
        # All three shifted external forces have positive delay.
        quot=lambda j:value(q.series,n-j)
        alt=lambda j:value(s.series,n-j)
        outer.append(-9*g*(b*quot(6)+c*alt(6)))
        recoil.append(9*g*b*c*k*(alt(8)-quot(8)))
        if n<=x2:
            tilt.append(9*h*(alt(4)-quot(4)))
            # First put X_n=0. Restoring it adds 6 U <U,X_n> to the force.
            p.append(coeff(X,X,n))
            core.append(-2*p.series[n]-9*h*k*(b*alt(6)+c*quot(6)))
            force=lin((1,product(core,X,n)),(1,product(tilt,Y,n)))
            d=n*(n+1)
            if n==2:
                assert force==nil
                xn=lin((A/2,U))
            else:
                xn=lin((Q(1,d),force),(6*dot(U,force)/(d*(d-6)),U))
            p.correct(2*dot(U,xn))
            core[n]+=6*dot(U,xn)
            X.append(xn)
            assert lin((d,xn))==lin((1,product(core,X,n)),(1,product(tilt,Y,n)))
        # The recoil term starts at order eight, hence needs only X_0,...,X_12.
        far=lin((1,product(recoil,X,n)),(1,product(outer,Y,n)))
        if n==3:
            assert far==nil
            yn=W
        else:yn=lin((Q(1,n*(n-3)),far))
        Y.append(yn)
        if n<=14:
            L.append(lin((1,yn),(c*k,vec(X,n-2))))
            R.append(lin((1,yn),(-b*k,vec(X,n-2))))
            q.append(coeff(L,L,n))
            s.append(coeff(R,R,n))
    u=[lin((i,v)) for i,v in enumerate(X)]
    v=[lin((i,w)) for i,w in enumerate(Y)]
    def readout(key,n):
        pairs={'a':(X,X),'b':(X,Y),'c':(Y,Y),'d':(X,u),'e':(u,Y),'f':(X,v),'g':(Y,v),'h':(u,u),'i':(u,v),'j':(v,v)}
        if key in pairs:
            x,y=pairs[key]
            assert n<len(x) and n<len(y)
            return coeff(x,y,n)
        if key=='low':return core[n]-3*coeff(X,X,n)
        if key=='mean':return b*q.series[n]+c*s.series[n]
        if key=='drift':return q.series[n]-s.series[n] # k times the answer
        if key=='sqMean':return b*coeff(L,L,n)+c*coeff(R,R,n)
        if key=='sqDiff':return coeff(L,L,n)-coeff(R,R,n) # k times the answer
        return {'coreF':core,'tiltF':tilt,'outerF':outer,'recoilF':recoil,'p':p.series}[key][n]
    return readout

names='o.z o.f₃ o.g₃ o.j₆ o.a₂ m.shift m.mix m.pressure m.g'.split()
weights=(0,3,3,6,2,2,4,6,6)

def collect(poly,n,scaled=False):
    """Eliminate b,c=1-b,k,h. For fixed exponents of z,A,F,G,J,h,g,
    the k-degree remaining after hk is D. Use the triangular basis
    (2b-1)^(D-2j) b^j (1-b)^j that starts in degree j with sign (-1)^D.
    For the two divided differences the input carries one extra k.
    """
    rows=defaultdict(dict)
    for (z,A,F,G,J,b,k,h,g),x in poly.d.items():
        d=k-h-int(scaled)
        assert 0<=b<=d
        rows[(z,F,G,J,A,d,h,g)][b]=x
    result={}
    for (z,F,G,J,A,d,h,g),u in rows.items():
        for j in range(d//2+1):
            x=(-1)**d*u.get(j,0)
            if not x:continue
            i=d-2*j
            mon=(z,F,G,J,A,i,j,h,g)
            assert sum(i*j for i,j in zip(mon,weights))==n-2*int(scaled)
            result[mon]=x
            for r in range(i+1):
                for t in range(j+1):
                    delta=comb(i,r)*2**r*(-1)**(i-r)*comb(j,t)*(-1)**t
                    u[j+r+t]=u.get(j+r+t,0)-delta*x
        assert not any(u.values()),u
    return result
def expressions():
    find=derive()
    def row(key,n):
        return collect(find(key,n),n,key in ('sqDiff','drift'))
    return row
def summands(d):
    if not d:yield '0'
    for i,(powers,x) in enumerate(sorted(d.items(),reverse=True)):
        factors=[nm+(f'^{e}' if e>1 else '') for nm,e in zip(names,powers) if e]
        if abs(x.numerator)!=1 or not factors:factors.insert(0,str(abs(x.numerator)))
        sign='-' if x<0 else ('+' if i else '')
        yield sign+'*'.join(factors)+('/'+str(x.denominator) if x.denominator!=1 else '')


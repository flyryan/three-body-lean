"""Check the 72-state arithmetic and the scalar phase inversion independently.

Standard library only. This reads the actual rational values from Fine.lean.
It does not integrate the equations or verify the initial segment. The
endpoint enclosure, analytical rate inequalities and hypotheses on the
two asymptotes are the inputs to this separate check. No native floats
are used even in the reporting of bounds.
"""
from fractions import Fraction as F
from math import isqrt, factorial
from pathlib import Path
from functools import lru_cache
import re

M = 10**36

def require(test, msg):
    if not test:
        raise ValueError(msg)

def lo(q): return q.numerator // q.denominator
def hi(q): return -lo(-q)
def fmt(x, upper):
    v = (hi if upper else lo)(F(x*10**12, M))
    return ('-' if v<0 else '')+str(abs(v)//10**12)+'.'+str(abs(v)%10**12).zfill(12)

class Interval:
    __slots__ = ("a","b")
    def __init__(self, a, b):
        require(a<=b, 'bad interval')
        self.a,self.b=a,b
    def __add__(self, y):
        y=I(y)
        return Interval(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __neg__(self): return Interval(-self.b,-self.a)
    def __sub__(self,y): return self+-I(y)
    def __rsub__(self,y): return I(y)+-self
    def __mul__(self,y):
        y=I(y)
        p=(self.a*y.a,self.a*y.b,self.b*y.a,self.b*y.b)
        return Interval(min(p)//M,-(-max(p)//M))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=I(y)
        require(y.a*y.b>0,'possible division by zero')
        return self*Interval(M*M//y.b,-(-M*M//y.a))
    def __rtruediv__(self,y): return I(y)/self
    def sqrt(self):
        require(self.a>=0,'negative radicand')
        return Interval(isqrt(self.a*M),1+isqrt(self.b*M))
    def __str__(self): return '['+fmt(self.a,False)+', '+fmt(self.b,True)+']'
    def __lt__(self,y): return self.b<I(y).a
    def __gt__(self,y): return self.a>I(y).b
    def subset(self,a,b):
        require(a<self and self<b, f'outside {a}..{b}: {self}')

def I(a,b=None):
    if isinstance(a,Interval): return a
    return Interval(lo(F(a)*M),hi(F(a if b is None else b)*M))

def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
def norm(x):return dot(x,x).sqrt()
def minus(x,y):return [a-b for a,b in zip(x,y,strict=True)]
def vectors(v):
    a,b,c=v[:3],v[3:6],v[6:9]
    return (minus(c,b),minus(a,[(4*i+5*j)/9 for i,j in zip(b,c,strict=True)]),
            norm(minus(a,b)),norm(minus(a,c)))

def direct():
    for name,k,e,j,w,ratio,es in [
        ('3-4-5',9,9,F(35,100),3,F(7,60),F(1751,1800)),
        ('36-77-85',162,14,F(11,4),F(47,10),F(517,6480),F(104129,104976))]:
        require(j*w/k==ratio<F(1,8), 'units invariant test')
        require(1-2*e*j*j/(k*k)==es>F(9,16), 'eccentricity test')
        print(name,'squared eccentricity >=',es,'spin-speed upper limit <=',ratio)

def endpoint():
    source=Path(__file__).parent/'Ephem/Fine.lean'
    vs=[F(x) for x in re.findall(r'-?\d+/\d+', source.read_text())]
    require(len(vs)==20 and vs[-2:]==[F(1,10**14)]*2, 'endpoint format')
    # Enlarge each ball to an independent Cartesian cube.
    data=[I(x-e,x+e) for x,e in zip(vs[:18],[vs[-2]]*9+[vs[-1]]*9,strict=True)]
    x,y,ab,ac=vectors(data[:9])
    u,w,_,_=vectors(data[9:])
    r,R=norm(x),norm(y)
    speed=dot(y,w)/R
    spin=(dot(x,x)*dot(u,u)-dot(x,u)*dot(x,u)).sqrt()
    E=dot(u,u)/2-9/r
    W=3*((1/ab-1/R)*9/5+(1/ac-1/R)*9/4)
    H=E-W
    p=(-2*E).sqrt()*dot(x,u)/9
    q=1+2*E*r/9
    print('72: r, R, radial speed, spin',r,R,speed,spin)
    print('72: binary energy, corrected energy',E,H)
    print('72: sine, cosine',p,q)
    p.subset('0.8060133','0.8060135')
    q.subset('-0.5726031','-0.5726028')
    require(p*p+q*q<1,'ellipse')
    # Check the launch test via actual radii, avoiding rounded sample bounds.
    L,v=I('9/8'),I('43/20')
    d=R-5*L/9
    tail=1/(2*v*d*d)
    work=6*(9*L/2).sqrt()
    require(d>0 and speed>0 and v*v<speed*speed-24/d,'departure')
    require(E+work*tail<-9/L,'binding')
    require(I('1/4')+I('9/2')*L*L*tail<spin,'spin')
    U=norm(w)+12/(v*d)
    B=U*3*L*L/v/(d*d*d)
    require(U>v and U<'5/2' and B<'0.0001275','corrected energy')
    z=I('-1','1')*2*B-2*H
    z.subset('16.289425','16.289941')
    n=z.sqrt()*z/9
    n.subset('7.304931','7.305279')
    print('squared root, mean motion',z,n)
    fs=work*L/18+z.sqrt()*6*L*L/9
    fc=work*2*L/9
    require((2*fs+fc)*tail+I('.000174')*929<'.165','mean cost')
    require((fs+fc)*tail<'.0017','scale cost')
    return I('.8060133','.8060135'),I('-.5726031','-.5726028')

def mach(n):
    # Alternating series for arctan(1/n), 48 terms then a positive remainder.
    return I(sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(48)))+I(0,F(1,97*n**97))

PI=16*mach(5)-4*mach(239)
PI.subset('3.14159265358979323846264338327','3.14159265358979323846264338328')

@lru_cache(None)
def trig(a,b):
    x=F(a+b,2*M)
    y=I(x)
    c,s=I(1),y
    t=y
    for j in range(2,51):
        t=t*y/j
        if j%2: s=s+(t if j%4==1 else -t)
        else: c=c+(t if j%4==0 else -t)
    # Both degree-50 Taylor polynomials with a 51st derivative bounded by 1.
    # The first derivative also bounds the cost of the half-width.
    d=abs(x)**51/factorial(51)+F(b-a,2*M)
    return s+I(-d,d),c+I(-d,d)

def enclose(p,q,t,turn=1079,limit=13):
    # Reduce by an integer choice, not an assumption about revolution count.
    m=I('7.305105')*(I(t)-72)-2*turn*PI+I('-.165','.165')
    residues=m-p+I(-1,1)
    require(-6<residues and residues<6,'domain after subtracting 1079 turns')
    stack=[(-6*M,6*M,0)]
    out=[]
    steps=0
    while stack:
        a,b,depth=stack.pop()
        steps+=1
        s,c=trig(a,b)
        u=Interval(a,b)
        mean=u-p*c-q*s+p
        if mean<m or m<mean: continue
        if depth<limit:
            j=(a+b)//2
            stack.extend([(a,j,depth+1),(j,b,depth+1)])
            continue
        out.append(9*(1+p*s-q*c+I('-.0017','.0017'))/I('16.289425','16.289941'))
    require(out,'empty cover')
    return Interval(min(y.a for y in out),max(y.b for y in out)),steps

def main():
    direct()
    p,q=endpoint()
    for t,l,h in [('999.8682',0,'.284'),('1000','.647','.803'),('1000.2983','1.095','1.102')]:
        d,count=enclose(p,q,t)
        d.subset(l,h)
        print(t,d,'cells tested',count)
    # Negative controls. These bounds must not qualify for the swapped date.
    for t,l,h in [('999.8682','1.095','1.102'),('1000',0,'.284'),('1000.2983','.647','.803')]:
        d,_=enclose(p,q,t)
        require(d<l or h<d,'crossed-date control')
    print('PASS 2 launch exclusions, endpoint, 3 date bounds, 3 disjoint controls')

if __name__=='__main__': main()

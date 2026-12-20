"""Check the two model sets on equal masses, including inclusions, mixed unions and orientation errors."""
from fractions import Fraction as Q
from itertools import product
def scale(k,x):return tuple(k*a for a in x)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cross(x,y):return tuple(x[(j+1)%3]*y[(j+2)%3]-x[(j+2)%3]*y[(j+1)%3] for j in range(3))
def neg(x):return scale(-1,x)
def sub(x,y):return tuple(a-b for a,b in zip(x,y))

X=(Q(2,3),Q(1,3),Q(-2,3))
Y=(Q(1,3),Q(2,3),Q(2,3))
Z=(Q(0),)*3
class State:
    def __init__(self,R,n,s,v,w):
        self.n,self.s,self.v,self.w=n,s,v,w
        self.X,self.Y=scale(R,n),scale(R*s,n)
        J=lambda a:a/abs(a)**3
        self.ax=scale((J(s)-2-J(1+s))/R**2,n)
        self.ay=scale((1-J(1+s)-2*J(s))/R**2,n)
        self.euler=(w==scale(s,v) and self.ay==scale(s,self.ax))
        self.inline=cross(self.X,v)==cross(self.X,w)==Z
        self.H=cross(self.X,v)
        self.A=sub(cross(v,self.H),scale(Q(5,4),n))
        self.e=dot(v,v)-Q(5,2)/R
        self.h=(dot(v,v)+dot(v,w)+dot(w,w))/3-(1+1/abs(s)+1/abs(1+s))/R
    def contains(self,b):
        if self.euler:return b.euler and (self.s,self.H,self.A,self.e)==(b.s,b.H,b.A,b.e)
        assert self.inline
        return b.inline and self.h==b.h and self.n==b.n and self.s*b.s>0 and (1+self.s)*(1+b.s)>0

def line(h,n,s,d,e):
    R=(1+1/abs(s)+1/abs(1+s))/((d*d+d*e+e*e)/3-h)
    return State(R,n,s,scale(d,n),scale(e,n))

h=Q(-1,4)
moving=line(h,X,Q(2),Q(0),Q(0))
radial=line(h,X,Q(1),Q(1),Q(1))
assert not moving.euler and moving.inline and radial.euler
assert moving.contains(radial) and not radial.contains(moving)
R=Q(5)
base=State(R,X,Q(1),scale(Q(1,2),Y),scale(Q(1,2),Y))
assert base.euler and not base.inline and base.h==h and base.A==Z
mixed=lambda b:moving.contains(b) or base.contains(b)
hits=wrong=circles=excluded=0
for n,s,d,e,u in product((X,neg(X),Y),(Q(1),Q(2),Q(1,3),Q(-2),Q(-1,2),Q(-1,3)),range(-2,3),range(-2,3),(h,Q(-3,4))):
    b=line(u,n,s,Q(d),Q(e))
    assert b.inline and b.h==u and b.euler==(s in (1,-2,Q(-1,2)) and s*d==e)
    truth=n==X and s>0 and u==h
    assert moving.contains(b)==mixed(b)==truth
    assert b.contains(moving)==(truth and not b.euler)
    assert radial.contains(b)==(truth and b.euler)
    if truth:hits+=1
    else:wrong+=1
for j in map(Q,range(-12,13)):
    c=(1-j*j)/(1+j*j)
    s=2*j/(1+j*j)
    n=sub(scale(c,X),scale(-s,Y))
    v=scale(Q(1,2),cross(cross(X,Y),n))
    b=State(R,n,Q(1),v,v)
    backwards=State(R,n,Q(1),neg(v),neg(v))
    assert b.contains(base) and base.contains(b) and mixed(b)
    assert backwards.h==h and not mixed(backwards)
    assert not moving.contains(b)
    circles+=1
    for f in (Q(1,2),Q(2)):
        bad=State(R,n,f,v,v)
        assert not bad.euler and not bad.inline and not mixed(bad)
        excluded+=1
print('PASS',hits,'line inclusions,',wrong,'chamber or energy rejections,',circles,'circular orientations and reversals,',excluded,'transverse countertests')

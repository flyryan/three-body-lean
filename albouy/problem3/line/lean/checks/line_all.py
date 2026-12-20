"""Independent centered Cartesian probes, including stationary-shape and moving-line failures."""
from fractions import Fraction as F
from itertools import permutations,product
from collections import Counter

def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(t,q): return tuple(t*v for v in q)
def cross(u,v): return u[0]*v[1]-u[1]*v[0]
def dot(u,v): return sum(x*y for x,y in zip(u,v))
def center(m,v):
    c=tuple(sum(w*z for w,z in zip(m,h))/sum(m) for h in zip(*v))
    return tuple(sub(w,c) for w in v)
def gaps(a):return sub(a[1],a[0]),sub(a[2],a[1])
def trial(m,Q,V,Gfactor,name):
    q=center(m,Q)
    v=center(m,V)
    K=sum(w*dot(u,u) for w,u in zip(m,v))/2
    U=sum(m[i]*m[j]/abs(q[i][0]-q[j][0]) for j in range(3) for i in range(j))
    G=Gfactor*K/U if K else F(1)
    assert G>0
    energy=K-G*U
    a=[];jerk=[]
    for i in range(3):
        b=c=(0,0)
        for j in range(3):
            if i==j: continue
            d=sub(q[j],q[i]);l=abs(d[0])
            h=sub(v[j],v[i]);w=G*m[j]/l**3
            b=add(b,mul(w,d))
            c=add(c,mul(w,sub(h,mul(3*dot(d,h)/l**2,d))))
        a.append(b);jerk.append(c)
    X,Y=gaps(q);R,S=gaps(v);A,B=gaps(a);J,L=gaps(jerk)
    t=dot(X,Y)/dot(X,X)
    assert Y==mul(t,X)
    # Compute the area derivatives directly without reducing to the central equation.
    d1=cross(R,Y)+cross(X,S)
    d2=cross(A,Y)+2*cross(R,S)+cross(X,B)
    d3=cross(J,Y)+3*cross(A,S)+3*cross(R,B)+cross(X,L)
    identity=(S==mul(t,R) and B==mul(t,A))
    line=(cross(X,R)==cross(X,S)==0)
    assert (identity or line)==(d1==d2==d3==0)
    assert identity==(name in ('Euler','rotating'))
    assert line==(name in ('Euler','first','second','rest'))
    if name.startswith('leave'):
        assert next(i for i,w in enumerate((d1,d2,d3),1) if w)==int(name[-1])
    if name in ('second','rest'):
        assert S==mul(t,R) and B!=mul(t,A)
    if name=='first':assert S!=mul(t,R)
    return (energy>0)-(energy<0)

seen=Counter()
examples=[(F(1),(F(1),F(1),F(1))),(F(1),(F(2),F(1),F(2))),
          (F(3,2),(F(2),F(3),F(3531,392))),(F(2),(F(2),F(3),F(397,19)))]
for (s,m),idx,sg in product(examples,permutations(range(3)),(-1,1)):
    Q=tuple((sg*z,0) for z in (F(0),F(1),1+s))
    wrong=m[:2]+(m[2]+F(1,7),)
    def perm(q):return [q[i] for i in idx]
    for M,V,r,name in [(m,(1,0),(0,0),'Euler'),(m,(2,1),(0,0),'rotating'),
            (m,(1,0),(1,0),'first'),(wrong,(1,0),(0,0),'second'),
            (wrong,(0,0),(0,0),'rest'),(m,(1,0),(0,1),'leave1'),
            (m,(1,1),(1,0),'leave2'),(wrong,(1,1),(0,0),'leave3')]:
        H=((0,0),V,add(mul(1+s,V),r))
        for g in ([F(1)] if name=='rest' else [F(1,2),F(1),F(2)]):
            e=trial(perm(M),perm(Q),perm(H),g,name)
            seen[name,e]+=1
assert len(seen)==22 and set(seen.values())=={48}
print('PASS', sum(seen.values()),'launches, 48 per permitted energy and case, including',
      sum(v for (k,e),v in seen.items() if k.startswith('leave')),'departing lines')

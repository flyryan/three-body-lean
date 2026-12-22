"""Direct particle pulls on integer right triangles in rationally tilted planes."""
from fractions import Fraction as F
from itertools import product,permutations
from math import isqrt
I=range(3)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cross(x,y):return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in I)
def scale(t,x):return tuple(t*u for u in x)
def add(*x):return tuple(map(sum,zip(*x)))
def sub(x,y):return add(x,scale(-1,y))
def lens(x):
    t=dot(x,x)
    u=F(isqrt(t.numerator),isqrt(t.denominator))
    assert t==u*u
    return u
def cycle(q):return [sub(q[(i+1)%3],q[i]) for i in I]
def sample(p,m):
    u=cycle(p)
    a=[add(*(scale(F(m[j],lens(sub(p[j],p[i]))**3),sub(p[j],p[i])) for j in I if i!=j)) for i in I]
    q=cycle(a)
    n=cross(u[0],u[1]);area=lens(n);n=scale(1/area,n)
    J=[cross(n,x) for x in u]
    r=[lens(x) for x in u]
    k=[dot(x,y)/d**2 for x,y,d in zip(u,q,r)]
    h=[dot(x,y)/d**2 for x,y,d in zip(J,q,r)]
    return u,q,r,J,k,h,area
def pts(r,d):
    return [(F(0),)*3,scale(F(r,3),(1,2,2)),add(scale(F(r,3),(1,2,2)),scale(F(d,3),(2,1,-2)))]
def diagrams():
    for r,d in [(4,3),(12,5),(15,8),(24,7),(20,21)]:
        for labels in permutations(I):
            for mass in [(1,1,1),(1,2,7),(4,2,2),(3,10,5),(72520,71736,33855)]:
                yield [pts(r,d)[i] for i in labels],[mass[i] for i in labels]
if __name__=='__main__':
    seen=bad=0
    for p,m in diagrams():
        u,q,r,J,k,h,area=sample(p,m)
        assert add(*u)==add(*J)==add(*q)==(0,0,0)
        for i in I:
            a,b=(i+1)%3,(i+2)%3
            assert h[i]==m[b]*(r[a]**-3-r[b]**-3)*area/r[i]**2!=0
            assert add(scale(k[i],u[i]),scale(h[i],J[i]))==q[i]
            assert dot(q[i],q[i])/r[i]**2-k[i]**2==h[i]**2
            assert add(scale(k[i],u[i]),scale(-h[i],J[i]))!=q[i]
            bad+=1
            for j in I:
                assert dot(u[i],u[j])**2+dot(J[i],u[j])**2==r[i]**2*r[j]**2
                assert dot(u[i],J[j])==-dot(J[i],u[j])
                seen+=1
    print(f'PASS {seen} planar determinant tests, {bad} signed height formulas in tilted planes, all reversed heights rejected')

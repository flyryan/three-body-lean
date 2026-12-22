"""Independent exact coefficient check for the two launches.

Both paths start at the coordinate vectors with the printed velocities
multiplied by the same scalar u. Work in Q[A,B,C,u] with
(A,B,C) = (G m1,G m2,G m3)/(2 sqrt(2)). A series stores Taylor
coefficients in physical time, without the factorial. No third-party code.
"""
from fractions import Fraction as Q
from math import factorial
from itertools import permutations

def put(p, key, x):
    if x:
        p[key]=p.get(key,Q(0))+x
        if not p[key]:del p[key]

class P(dict):
    """Monomials are sorted strings of the parameter names."""
    def __add__(self,other):
        p=P(self)
        for k,v in polynomial(other).items():put(p,k,v)
        return p
    __radd__=__add__
    def __mul__(self,other):
        p=P()
        for i,a in self.items():
            for j,b in polynomial(other).items():
                put(p,''.join(sorted(i+j)),a*b)
        return p
    __rmul__=__mul__
    def __sub__(self,other):return self+(-1)*other
    def __truediv__(self,n):return self*Q(1,n)

def polynomial(x):
    if isinstance(x,P):return x
    return P({'':Q(x)}) if x else P()

A,B,C,u=(P({k:Q(1)}) for k in 'ABCu')
m=A,B,C
points=((1,0,0),(0,1,0),(0,0,1))
plus=((1,2,0),(-1,0,1),(1,-1,0))
minus=((1,0,2),(1,0,-1),(-1,1,0))
pairs=((0,1),(1,2),(2,0))

def power(s,exponent):
    # s(0)=1. For w=s^exponent solve s*w'=exponent*s'*w.
    assert s[0]==polynomial(1)
    w=[polynomial(1)]
    for j in range(1,len(s)):
        w.append(sum(((exponent+1)*k-j)*s[k]*w[j-k]
                     for k in range(1,j+1))/j)
    return w

def squared(edge):
    return [sum(edge[k][i]*edge[j-k][i] for k in range(j+1) for i in range(3))/2
            for j in range(len(edge))]

def gap(q,i,j,n):
    return [[q[k][j][d]-q[k][i][d] for d in range(3)] for k in range(n+1)]

def solve(v,positions=points,masses=m):
    q=[[[polynomial(x) for x in row] for row in positions],
       [[u*x for x in row] for row in v]]
    for n in range(4):
        a=[[P() for _ in range(3)] for _ in range(3)]
        for i,j in pairs:
            edge=gap(q,i,j,n)
            inv=power(squared(edge),Q(-3,2))
            for d in range(3):
                force=sum(edge[k][d]*inv[n-k] for k in range(n+1))
                a[i][d]=a[i][d]+masses[j]*force
                a[j][d]=a[j][d]-masses[i]*force
        for d in range(3):assert not sum(masses[i]*a[i][d] for i in range(3))
        q.append([[x/((n+2)*(n+1)) for x in row] for row in a])
    return {frozenset((i,j)):power(squared(gap(q,i,j,5)),Q(1,2)) for i,j in pairs}

def difference(left,right):
    return [[factorial(j)*(x-y) for j,(x,y) in enumerate(zip(
        left[frozenset(pair)],right[frozenset(pair)],strict=True))] for pair in pairs]

def run():
    if not __debug__:raise RuntimeError('run without -O')
    expected=[[P() for _ in range(5)]+[27*u*u*u*z] for z in (C,P(),(-1)*B)]
    for perm in permutations(range(3)):
        order=lambda v:tuple(v[i] for i in perm)
        left,right=(solve(order(v),order(points),order(m)) for v in (plus,minus))
        for pair,row in zip(pairs,difference(left,right),strict=True):
            original=frozenset(order(points)[i] for i in pair)
            k=next(k for k,ij in enumerate(pairs) if frozenset(points[i] for i in ij)==original)
            assert row==expected[k]
    left,right=solve(plus),solve(minus)
    assert difference(left,right)==expected
    assert difference(right,left)!=expected
    assert difference(solve(plus,masses=(A,C,B)),solve(minus,masses=(A,C,B)))!=expected
    # Every single-coordinate unit perturbation changes a first derivative.
    for i in range(3):
        for j in range(3):
            v=[list(p) for p in minus]
            v[i][j]+=1
            assert any(row[1] for row in difference(left,solve(v)))
    print('Six permutations and 11 negative controls passed in Q[A,B,C,u].')
    print('Distance derivatives divided by sqrt(2), V+ minus V-')
    print('0 through 4: zero. 5: (27 C u^3, 0, -27 B u^3).')
    print('Physical distances, u=1: (27 G m3/2, 0, -27 G m2/2).')

if __name__=='__main__':run()

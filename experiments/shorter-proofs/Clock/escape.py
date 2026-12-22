"""Independent rational examples for separation and the first differing jet.

This tests the initial inequalities and finite Taylor coefficients. Global
existence is a theorem in Separated.lean. There is no numerical integration.
Run from this directory with Python 3.10 or later. The Cartesian Newton
recurrence and the initial matched pairs come from ../Orders/direct.py.
"""
import sys
from pathlib import Path
from fractions import Fraction as F
from itertools import permutations
from collections import Counter
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Orders'))
from direct import (add, sub, mul, dot, cross, square, basis, edges, readings,
                    skew, geometry, line, coefficients)

def translate(v, s, direction):
    return tuple(add(u, mul(s, d)) for u, d in zip(v, direction, strict=True))

def velocities(p, r, order):
    if order == 2:
        v, _ = line(p, r)
        normal = next(q for e in basis if any(q := cross(edges(p)[0], e)))
        z = tuple(mul(i, normal) for i in range(3))
        assert readings(p, z) == (0, 0, 0) and all(map(any, edges(z)))
        return lambda s: (translate(v, s, z), translate(v, s + 1, z))
    v, w = geometry(p, r)
    z = tuple(sub(j, k) for j, k in zip(v, w, strict=True))
    assert readings(p, z) == (0, 0, 0) and all(map(any, edges(z)))
    assert skew(p, v) != skew(p, w)
    def pair(s):
        a, b = translate(v, s, z), translate(w, -s, z)
        for u, y, u0, h in zip(edges(a), edges(b), edges(v), edges(z), strict=True):
            assert square(u) == square(y) == square(u0) + s*(s+1)*square(h)
        assert skew(p,a)-skew(p,b) == (1+2*s)*(skew(p,v)-skew(p,w))
        return a, b
    return pair

def compare(p, r, m, b, g, degree, d):
    # G=g b^(3/2). Replace sqrt(2) by 3/2 for a rational upper bound.
    assert b in (1, 2) and g > 0 and d > 0
    A = g*(1 if b == 1 else 3)*sum(m)/d**2
    B = d + 2*A
    assert all(4*d**2 < square(x) for x in edges(p))
    def fast(v):
        return all(2*B**2+(dot(x,u)/d)**2 <= square(u)
                   for x,u in zip(edges(p),edges(v),strict=True))
    pair = velocities(p, r, degree)
    for k in range(128):
        s = 2**k
        u,v = pair(s)
        if fast(u) and fast(v):
            break
    else:
        raise AssertionError("No separated witness found")
    assert readings(p,u) == readings(p,v) == r
    # Independently check the strict quadratic free-line margin on each
    # whole time ray via the discriminant, rather than by sampling times.
    for w in (u,v):
        for x,y in zip(edges(p),edges(w),strict=True):
            for sign in (-1,1):
                a, c = square(y)-B**2, square(x)-d**2
                b1 = sign*dot(x,y)-d*B
                assert a > 0 and c > 0 and b1*b1 < a*c
    left = coefficients(p,u,m,b,g)[0]
    right = coefficients(p,v,m,b,g)[0]
    assert left[:degree] == right[:degree] and left[degree] != right[degree]
    # A perturbation of just one initial velocity along the first edge
    # always upsets the first derivative agreement.
    wrong = (add(v[0],edges(p)[0]), v[1], v[2])
    assert readings(p,wrong)[0] != r[0]
    return k

def main():
    cases=[(2,1,((0,0,0),(2,0,0),(7,0,0))),
           (3,1,((0,0,0),(3,0,0),(3,4,0))),
           (3,1,((0,0,0),(36,0,0),(36,77,0))),
           (4,2,basis)]
    total=Counter()
    peak=0
    for base,b,pos in cases:
        for perm in permutations(range(3)):
            p=tuple(tuple(map(F,pos[i])) for i in perm)
            for m,g in [((1,1,1),F(1)), ((F(1,7),3,5),F(5,19))]:
                for rates in [(0,0,0),(-3,-3,-3),(2,1,-7),(F(-1,11),0,F(2,9))]:
                    r=tuple(map(F,rates))
                    deg=base+(base==4 and len(set(r))==1)
                    if base==2:
                        x,y,_=edges(p)
                        t=dot(x,y)/square(x)
                        r=r[:2]+((1+t)*(r[0]+r[1]/t),)
                    for d in [F(1,3),F(7,10)]:
                        peak=max(peak,compare(p,r,m,b,g,deg,d))
                        total[deg]+=1
    assert total=={2:96,3:192,4:48,5:48}
    print('First differences by order:',dict(sorted(total.items())))
    print('Strict free-line discriminants:',12*sum(total.values()))
    print('Deliberately perturbed velocities rejected:',sum(total.values()))
    print('Largest doubling exponent in this finite sample:',peak)
if __name__ == '__main__':
    assert __debug__
    main()

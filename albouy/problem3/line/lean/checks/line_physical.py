"""The long edge identifies the order, including both reflected orientations."""
from fractions import Fraction as F
from itertools import permutations, product
edges=((0,1),(1,2),(0,2))
passed=bad=flat=tilt=0
for labels,m,sign,X,Y in product(permutations(range(3)),((1,1,1),(3,2,3),(3,5,7),(2,1,2)),
                                  (-1,1),(F(2),F(5,9),F(1,3)),(F(2),F(8,3))):
    a,b,c=labels
    z=[F(0)]*3
    z[b]=X
    z[c]=X+Y
    t=sum(p*q for p,q in zip(m,z))/sum(m)
    u=(F(2,3)*sign,F(-2,3)*sign,F(1,3)*sign)
    q=[tuple((p-t)*r for r in u) for p in z]
    dif=[tuple(y-x for x,y in zip(q[i],q[j])) for i,j in edges]
    ls=[abs(z[j]-z[i]) for i,j in edges]
    assert all(sum(y*y for y in d)==l*l for d,l in zip(dif,ls))
    def ords(vals):
        return {(i,j,k) for i,j,k in permutations(range(3)) if vals[i]+vals[j]==vals[k]}
    both=ords(ls)
    assert len(both)==2
    for i,j,k in permutations(range(3)):
        if (i,j,k) not in both:
            bad+=1
            continue
        assert set(edges[k])=={a,c} and b in edges[i] and b in edges[j]
        p,r,s=(F(m[l]*m[o]) for l,o in (edges[i],edges[j],edges[k]))
        M=m[0]*m[1]*m[2]
        got=(p*s/M,p*r/M,r*s/M)
        want=(m[a],m[b],m[c])
        assert got in (want,want[::-1])
        passed+=1
    flat+=1
    # Tilt the middle point by a fixed nonparallel unit vector. Strict triangle.
    step=(F(3,5),F(4,5),F(0))
    assert sum(x*y for x,y in zip(u,step))**2<1
    q[b]=tuple(x+y for x,y in zip(q[b],step))
    d2=[sum((x-y)**2 for x,y in zip(q[i],q[j])) for i,j in edges]
    assert 2*sum(d2[i]*d2[j] for i,j in edges)-sum(s*s for s in d2)>0
    tilt+=1
assert (flat,passed,bad,tilt)==(288,576,1152,288)
print(f"PASS {flat} centered lines, {passed} orders, {bad} wrong orders and {tilt} noncollinear controls")

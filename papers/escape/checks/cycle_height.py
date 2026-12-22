"""Fixed-position rank checks in mass-scaled Jacobi axes X=(r,0,0), Y=(0,s,0)."""
from fractions import Fraction as F
from itertools import product

def rank(rows):
    rows=[list(map(F,row)) for row in rows]
    piv=0
    for i in range(6):
        for j in range(piv,len(rows)):
            if rows[j][i]:
                break
        else:
            continue
        rows[piv],rows[j]=rows[j],rows[piv]
        a=rows[piv]
        for j in range(piv+1,len(rows)):
            b=rows[j]
            rows[j]=[t-b[i]*u/a[i] for t,u in zip(b,a)]
        piv+=1
    return piv

n=rest=0
for r,s,A,B in product((1,2,4),(3,6),(1,3,11),(2,7)):
    # Differential of A X cross V + B Y cross W.
    l=[[0,0,0,0,0,B*s],[0,0,-A*r,0,0,0],[0,A*r,0,-B*s,0,0]]
    # The rates V,W in the two distinguished axis directions.
    x=[[0,s,0,0,0,0],[0,0,0,r,0,0]]
    for u,v,p,q in product((-3,0,1),(0,7),(-2,0,4),(-7,0,1)):
        if p*q:continue
        # Differentials of kinetic energy and V dot W.
        e=[A*u,0,A*p,0,B*v,B*q]
        h=[0,v,q,u,0,p]
        assert rank(l+[e])==3+bool(u or v)
        assert rank(l+x+[e,h])==4+bool(u or v)
        if u or v:
            n+=1
        else:
            rest+=1
assert n and rest
print("PASS",n,"rank four and five comparisons,",rest,"vanishing radial rate controls")

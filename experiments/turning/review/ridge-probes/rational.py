"""Test both branches of the collinear escape equations with arbitrary rational
strictly ordered velocities and matching central masses. Algebraic residual
tests only. No claim about existence if any nonvanishing condition fails.
"""
from jets import C, zero, one, p, t, z, m, b, r, fmpq, expand
from flint import nmod_poly as N
from math import isqrt

X0 = (0,1,2,3), (63,148,107,126)
X1 = (0,2,3,6), (195,52,21,780)

def rows(v, weights):
    data=dict(v=v,masses=weights)
    # r is the third component of the nonlinear displacement T=(0,0,r,t).
    lev = {n: F/m**(1 if n%2 else 2) for n,F in expand(7,D=r,B=zero,**data).items() if n>=5}
    inc = {n: F/m for n,F in expand(7,D=r,B=one/2,**data).items() if n>=4}
    probe = {n:F/m for n,F in expand(3,D=r,**data).items() if n>=4}
    A,B=lev[5],lev[6]
    P=inc[4]
    assert probe[4]==2*b*P
    J=A.subs({1:0})
    assert A==J+p*P/2
    k=B.derivative(1)/A.derivative(1)
    assert k.is_constant()
    g=B-k*A
    assert all(i[0]+i[5]==3 for i in g.to_dict())
    assert (probe[5]-(1-4*b**2)*J)/P
    for n in lev:
        assert all(i[3]%2==0 and i[3]+2*i[2]<=n-5-(n%2==0) for i in lev[n].to_dict())
    return P,J,g,k,lev,inc

def red(F,prime,T,i,j):
    # T can be a nmod_poly. Evaluate t at T and r=1, retain variables p,z,m.
    a = N([],prime)
    for word, coeff in F.to_dict().items():
        sign=1
        for u,h in zip((T,i,j,N([0,1],prime)),word):
            if h:sign=sign*(u**h)
        assert word[4]==0
        a+=sign*(int(coeff.p)*pow(int(coeff.q),-1,prime)%prime)
    return a

def probe(data, prime):
    P,J,g,k,lev,inc=data
    s=N([0,1],prime)
    p0,j0,g0=[red(A,prime,s,0,0) for A in (P,J,g)]
    if [p0.degree(),g0.degree()]!=[2,3] or not p0.gcd(j0*g0).degree()==0:return
    roots=[sorted(int(x) for x,n in row.roots()) for row in (p0,g0)]
    if list(map(len,roots))!=[2,3]:return
    output = [prime, roots,[]]
    for T in roots[0]:
        def Q(n,h=0,u=0):return red(inc[n],prime,T,h,u)
        q6=Q(6)
        a=Q(6,1)-q6
        if a.degree()!=0 or q6.degree()>1:return
        pitch=-q6*pow(int(a[0]),-1,prime)
        q7=Q(7,pitch)
        c=Q(7,pitch,1)-q7
        if c.degree()!=0 or q7.degree()>2:return
        width=-q7*pow(int(c[0]),-1,prime)
        f8,f9=[Q(n,pitch,width) for n in (8,9)]
        if f8.degree()!=3 or f8.gcd(f9).degree()!=0:return
        output[-1].append((T,str(pitch),str(width),str(f8),str(f9)))
    output.append([])
    for T in roots[1]:
        h=-2*int(j0(T))*pow(int(p0(T)),-1,prime)%prime
        def L(n,u):return red(lev[n],prime,T,h,u)
        # Rows 7,8 are affine in m^2 and z, regardless of vanishing pivots.
        def affine(n):
            a=L(n,0)
            return int(a[0]),int(a[2]),int(L(n,1)[0]-a[0])
        A,B,C=affine(7)
        D,E,F=affine(8)
        det=(B*F-C*E)%prime
        if not det:return
        m2=(D*C-A*F)*pow(det,-1,prime)%prime
        width=(E*A-D*B)*pow(det,-1,prime)%prime
        if L(7,width)%(s*s-m2) or L(8,width)%(s*s-m2):raise ArithmeticError()
        f9=L(9,width)%(s*s-m2)
        if f9.degree()!=0:return
        output[-1].append((T,h,m2,width,str(f9)))
    return output

def search(data,limit=800):
    for q in range(11,limit):
        if any(q%p==0 for p in range(2,isqrt(q)+1)):continue
        try:
            res=probe(data,q)
        except (ValueError,ZeroDivisionError):
            continue
        if res: return res

if __name__=="__main__":
    for d in [X0,X1]:
        test=rows(*d)
        print(d)
        print(test[:4])
        print(search(test))

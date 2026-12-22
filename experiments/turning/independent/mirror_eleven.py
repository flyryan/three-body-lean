"""Independent particle calculation for the eleventh volume on symmetric sites.
Use python-flint 0.9.0. No imported proof generator or elimination data.
"""
from itertools import combinations,product
from functools import lru_cache
from flint import fmpq as Q, fmpq_mat
import hashlib,sys
I=range(4)
pairs=list(combinations(I,2))
def det(x,y,z):
    a,b,c=(x[i]-x[0] for i in (1,2,3))
    d,e,f=(y[i]-y[0] for i in (1,2,3))
    g,h,i=(z[i]-z[0] for i in (1,2,3))
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

@lru_cache(None)
def base(r,h,e):
    # Solve directly for the four unnormalized pulls.
    X=(Q(0),Q(1),1+r,2+r)
    T=(Q(0),e,1+e,Q(1))
    E=(Q(0),Q(1),Q(1),Q(0))
    A=fmpq_mat([[0 if j==i else Q(1 if j>i else -1)/(X[j]-X[i])**2 for j in I] for i in I])
    m=tuple(A.solve(fmpq_mat([[1+r/2+h-z] for z in X])).entries())
    def moment(*cols):
        out=[Q(0)]*4
        for i,j in pairs:
            d=X[j]-X[i]
            f=1/d**2
            for v in cols:f*=(v[j]-v[i])/d
            out[i]+=m[j]*f;out[j]-=m[i]*f
        return tuple(out)
    assert all(x+y==1+r/2+h for x,y in zip(X,moment()))
    D=det(X,T,E)
    def coeff(*cols):
        f=moment(*cols)
        return det(f,T,E)/D,det(X,f,E)/D,det(X,T,f)/D
    U,V,P=coeff(T)
    _,F,K=coeff(T,T)
    J=24*(coeff(E)[2]-1)-94*V
    N=35*F-24*(U+coeff(T,E)[2])
    G=2*P*N+K*J
    Y=tuple(P*t-K*x/2 for t,x in zip(T,X))
    Z=moment(Y)
    assert det(X,Y,Z)==D*P**3
    assert det(X,Y,moment(Y,Y))==0
    return X,m,Y,Z,G,P

@lru_cache(None)
def volume(r,h,e,R,W,bad=0):
    # No displacement projected into the moment basis in this loop.
    X,m,Y,Z,G,P=base(r,h,e)
    det0=det(X,Y,Z)
    assert det0 and R
    a=(Q(0),)*4
    C=[[X,a],[a,Y],[a,X]]
    D={(i,j):[(X[j]-X[i])**2] for i,j in pairs}
    F={(i,j):[(X[j]-X[i])**-3] for i,j in pairs}
    for n in range(1,10):
        L=[[Q(0)]*4 for _ in C]
        for i,j in pairs:
            ds=D[i,j];f=F[i,j]
            dif=[[v[j]-v[i] for v in c] for c in C]
            ds.append(sum(l*sum(x*y for x,y in zip(u,u[::-1])) for l,u in zip((1,R,W),dif)))
            # 2 D F' + 3 D' F = 0, D squared length and F inverse cube.
            f.append(-sum((2*n+k)*ds[k]*f[n-k] for k in range(1,n+1))/(2*n*ds[0]))
            for row,u in zip(L,dif):
                val=sum(x*y for x,y in zip(u,f[::-1]))
                row[i]+=m[j]*val
                row[j]-=m[i]*val
        for c,t in zip(C,L):
            c.append(tuple((u+(1-(1+bad)*n*(n-1)//2)*v)/(n*(n+1)) for u,v in zip(t,c[n])))
    def row(n):
        raw=sum(det(C[0][i],C[1][j],C[2][n-i-j]) for i in range(n-1) for j in range(1,n-i))
        return raw/(det0*R)
    return tuple(row(n) for n in range(5,12))

def samples():
    vals=[]
    for r,h,e in product([Q(1,2),Q(7,8),Q(1),Q(5,4)],[Q(1,5),Q(-1,9)],[Q(2,3),Q(-2,3),Q(-3)]):
        X,m,Y,Z,G,P=base(r,h,e)
        if not P:continue
        for R,W in [(Q(2),Q(3)),(Q(5),Q(7))]:
            V=volume(r,h,e,R,W)
            assert not V[0] and V[1]*960==-G
            assert V[-1] and V[-1]!=volume(r,h,e,R,W,1)[-1]
            vals.append([r,h,e,R,W,*V])
    return vals

if __name__=='__main__':
    L=samples()
    out=''.join(' '.join(map(str,x))+'\n' for x in L)
    if len(sys.argv)>1:
        with open(sys.argv[1],'x') as f:f.write(out)
    print('PASS raw volumes V5 through V11',len(L),'cases incl V6 = -G/960 and changed clock')
    print(hashlib.sha256(out.encode()).hexdigest(),str(L[0][-1]))

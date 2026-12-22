"""Exact normalized moment investigation for collinear central velocities.
The time variable s uses a signed scale m and one further unit in column 3.
"""
from flint import fmpq_mpoly_ctx, fmpq
from itertools import permutations

C = fmpq_mpoly_ctx.get(['t','p','z','m','b','r'])
t,p,z,m,b,r = C.gens()
one=1+t*0
zero=0*t
X=[i*one for i in range(4)]

def det(P,B,D):
    return sum((1 if (j-i)%3==1 else -1)*P[i]*B[j]*D[k]
               for i,j,k in permutations(range(3)))

def expand(N=7,T=t,P=p,Z=z,M=m,B=b,R=r,D=one,v=(0,2,3,6),masses=(195,52,21,780)):
    x=[i*one for i in v]
    masses=[M*mu for mu in masses]
    force=[sum((1 if j>i else -1)*masses[j]/(x[j]-x[i])**2 for j in range(4) if i!=j) for i in range(4)]
    lam=(force[0]-force[1])/x[1]
    assert all(force[i]-force[0]+lam*x[i]==0 for i in range(4))
    trow=[zero,zero,D,T]
    # store the third column divided by gamma, so the squared norm uses Z
    q=[[[x[i],zero,zero] for i in range(4)],
       [[B*trow[i],P*x[i]+trow[i],x[i]] for i in range(4)]]
    ratio={(i,j):[one] for i in range(4) for j in range(i)}
    scale={a:[one] for a in ratio}
    out={}
    for n in range(1,N+1):
        A=[[zero,zero,zero] for i in range(4)]
        for i,j in ratio:
            v=[[(u[j][k]-u[i][k])*one for u in q] for k in range(3)]
            R2, H=ratio[i,j],scale[i,j]
            R2.append(sum((Z if k==2 else 1)*v[k][a]*v[k][n-a]
                          for k in range(3) for a in range(n+1))/(x[i]-x[j])**2)
            H.append(-sum((2*n+a)*R2[a]*H[n-a] for a in range(1,n+1))/(2*n))
            F=[sum(H[n-a]*c[a] for a in range(n+1))/(x[i]-x[j])**3 for c in v]
            for k in range(3):
                A[i][k]+=masses[j]*F[k]
                A[j][k]-=masses[i]*F[k]
        q.append([[(A[i][k]+lam*(2-n*(n-1))*q[n][i][k]/2)/(n*(n+1))
                    for k in range(3)] for i in range(4)])
        cols=[[ [a[i][k]-a[0][k] for i in range(1,4)] for a in q] for k in range(3)]
        out[n+2]=sum(det(cols[0][j],cols[1][l],cols[2][n+2-j-l])
                       for j in range(n+1) for l in range(1,n+2-j))
    return out


def show(rows):
    for n,F in rows.items():
        supp=sorted({(k[1],k[2],k[3]) for k in F.to_dict()})
        print(n,len(F),"p,z,m",supp)
        if n in (4,5,6):print((F/m).factor())
if __name__=='__main__':
    show(expand(8,B=zero,D=r))
    show(expand(8,B=one/2,D=r))

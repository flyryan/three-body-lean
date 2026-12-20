"""Exact investigation of equally spaced limiting velocities.
python-flint 0.9, no floating point and no Lean inputs. Translation quotiented.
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

def expand(N=7,T=t,P=p,Z=z,M=m,B=b,R=r,exceptional=False):
    # w = a*s with a = divided difference in the transverse offsets.
    # mu and the masses in the recursion include the compensating factor.
    masses=[M*mu for mu in [63,22+63*R,63+22*R,63*R]]
    lam=M*151*(1+R)/4
    x=X
    trow=[0,0,0,1] if exceptional else [0,0,1,T]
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
                          for k in range(3) for a in range(n+1))/(i-j)**2)
            H.append(-sum((2*n+a)*R2[a]*H[n-a] for a in range(1,n+1))/(2*n))
            F=[sum(H[n-a]*c[a] for a in range(n+1))/(i-j)**3 for c in v]
            for k in range(3):
                A[i][k]+=masses[j]*F[k]
                A[j][k]-=masses[i]*F[k]
        q.append([[(A[i][k]+lam*(2-n*(n-1))*q[n][i][k]/2)/(n*(n+1))
                    for k in range(3)] for i in range(4)])
        cols=[[ [a[i][k]-a[0][k] for i in range(1,4)] for a in q] for k in range(3)]
        out[n+2]=sum(det(cols[0][j],cols[1][l],cols[2][n+2-j-l])
                       for j in range(n+1) for l in range(1,n+2-j))
    return out

if __name__=='__main__':
    rows=expand(5)
    for i,w in rows.items():
        print(i,w.degrees(),len(w))
        if i<=4:
            print((w/m).factor())

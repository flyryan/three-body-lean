"""Independent absolute-particle Newton check of the signed mass families.
No project functions or moment formulas used to solve for pitch and height.
Use Lagrange interpolation of volumes in the original particle frame.
"""
from itertools import combinations
from math import prod
I=range(4)
X=(0,2,3,6)
def inv(x):
    return pow(int(x),-1,p)
def solve(a):
    a=[list(b) for b in a]
    pivots=[]
    for i in range(len(a[0])):
        k=len(pivots)
        j=next((j for j in range(k,len(a)) if a[j][i]%p),None)
        if j is None: continue
        a[k],a[j]=a[j],a[k]
        r=inv(a[k][i])
        b=[x*r%p for x in a[k]]
        a[k]=b
        for j in range(k+1,len(a)):
            if a[j][i]%p:
                h=a[j][i]
                a[j]=[(x-h*y)%p for x,y in zip(a[j],b)]
        pivots.append(i)
        if k+1==len(a): break
    for k,i in reversed(list(enumerate(pivots))):
        for j in range(k):
            if a[j][i]%p:
                h=a[j][i]
                a[j]=[(x-h*y)%p for x,y in zip(a[j],a[k])]
    return a,pivots

def det(u,v,w):
    a,b,c=(x[1]-x[0] for x in [u,v,w])
    d,e,f=(x[2]-x[0] for x in [u,v,w])
    g,h,i=(x[3]-x[0] for x in [u,v,w])
    return (a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g))%p
def polyval(coeff,z):
    return sum(a*pow(z,i,p) for i,a in enumerate(coeff))%p
def basis(nodes):
    def phi(t):
        a=[1]
        for s in nodes:
            if s==t: continue
            b=inv(t-s)
            a=[(x-s*y)*b%p for x,y in zip([0]+a,a+[0])]
        return a
    return [phi(t) for t in nodes]
def fit(nodes,values):
    return [sum(a*b for a,b in zip(c,values))%p for c in zip(*basis(nodes))]

def flight(m,l,y,P,W,n):
    # Coordinates on the three physical axes, with no subtraction at label zero.
    S=[[X,y],[[0]*4,[(P*a+b)%p for a,b in zip(X,y)]],[[0]*4,X]]
    ds={(i,j):[(X[j]-X[i])**2] for i,j in combinations(I,2)}
    rs={(i,j):[inv((X[j]-X[i])**3)] for i,j in ds}
    for k in range(1,n):
        out=[[0]*4 for _ in S]
        for (i,j),d in ds.items():
            r=rs[i,j]
            U=[[(zt[j]-zt[i])%p for zt in z] for z in S]
            d.append(sum(h*sum(f*g for f,g in zip(u,reversed(u))) for h,u in zip((1,4,W),U))%p)
            # 2d r' + 3d' r = 0 on each edge.
            r.append(-sum((2*k+j1)*d[j1]*r[k-j1] for j1 in range(1,k+1))*inv(2*k*d[0])%p)
            for b,u in enumerate(U):
                f=sum(a*x for a,x in zip(r,reversed(u)))%p
                out[b][i]+=m[j]*f
                out[b][j]-=m[i]*f
        for c,z in enumerate(S):
            z.append([((1-k*(k-1)//2)*l*z[k][i]+out[c][i])*inv(k*(k+1))%p for i in I])
    return [sum(det(S[0][a],S[1][b],S[2][d-a-b]) for a in range(d+1) for b in range(d+1-a))%p for d in range(n+1)]
def scalar_pair(u,v): return -u*inv(v-u)%p

def check(p0):
    global p
    p=p0
    A=[[0 if i==j else (1 if i<j else -1)*inv((X[j]-X[i])**2)%p for j in I] for i in I]
    f,pv=solve([r+[1,-X[i]] for i,r in enumerate(A)])
    assert pv==[0,1,2,3]
    B,C=zip(*[r[4:] for r in f])
    def row(d,M,t,j=0):
        T=[0,0,1,t];E=[0,0,0,1]
        return [sum(A[i][r]*M[r]*pow((T[r]-T[i])*inv(X[r]-X[i]),d,p)*pow((E[r]-E[i])*inv(X[r]-X[i]),j,p) for r in I if r!=i)%p for i in I]
    def residual(Q,t):
        return det(X,[0,0,1,t],Q)*inv(2)%p
    def diag(t):
        l=residual(row(1,B,t),t)
        h=-residual(row(1,C,t),t)%p
        return h,l,[(h*a+l*b)%p for a,b in zip(B,C)]
    H,L,MM=zip(*[diag(t) for t in range(p)])
    hn,ln=[fit(range(3),w[:3]) for w in (H,L)]
    if p==31: assert hn==[14,8,3] and ln==[12,6,13]
    assert len(solve([hn+[0],[0]+hn,ln+[0],[0]+ln])[1])==4
    assert fit(range(3),[m[3] for m in MM[:3]])[2]==0
    vals={}
    ctr=0
    for t,(l,N) in enumerate(zip(L,MM)):
        assert residual(row(1,N,t),t)==0
        D=t*(t-2)*(t-4)%p
        if not D:
            assert not N[{0:2,2:1,4:0}[t]]
            assert all(residual(row(j,N,t),t)==0 for j in range(11))
            continue
        c=-residual(row(2,N,t),t)*inv(D)%p
        if c==0: continue
        T=[0,0,1,t]; Y=[x*c%p for x in T];F=c**3*D%p
        vals[t]=(c,[])
        for b in [1,2,3,4,5,6,7,p-2,p-1]:
            M=[b*x%p for x in N]
            def vol(P,W,n):return flight(M,l*b,Y,P,W,n)
            P=scalar_pair(vol(0,0,6)[6],vol(1,0,6)[6])
            W=scalar_pair(vol(P,0,7)[7],vol(P,1,7)[7])
            z=vol(P,W,10)
            assert not any(z[:8])
            assert vol(P+1,W,6)[6] and vol(P,W+1,7)[7]
            assert residual(row(2,M,t),t)*c*c*inv(b*F)%p==p-1
            # Compare with the stated sixth/seventh order moments separately.
            n=-row(1,M,t)[2]+row(1,M,t)[0]+3*inv(2)*(row(1,M,t)[1]-row(1,M,t)[0])
            k=-residual(row(0,M,t,1),t)
            q=residual(row(3,M,t),t)*inv(b*D)
            v=c*residual(row(4,M,t),t)*inv(b*D)
            d=(row(1,M,t)[1]-row(1,M,t)[0])*inv(2)*c
            assert P==(-48*n+3*k+40*q)*inv(120)%p
            u=l*b
            assert W==(-1860*u*n+160*u*k+88*n*n+44*n*k-7*k*k-1600*u*q+1600*n*q+4800*d+4800*q*q+7200*v)*inv(1200)%p
            vals[t][1].append((b,[a*inv(2*b*F*c)%p for a in z[8:]]))
            ctr+=1
    roots=list(vals)
    cn=fit(roots[:2],[vals[t][0] for t in roots[:2]])
    assert all(polyval(cn,t)==vals[t][0] for t in roots)
    if p==31: assert cn==[6,0]
    rows=[]
    for i in range(3):
        r,s=6+2*i,3+i
        M=[fit([a for a,g in vals[t][1][:s+1]],[g[i] for a,g in vals[t][1][:s+1]]) for t in roots[:r+1]]
        C0=[fit(roots[:r+1],v) for v in zip(*M)]
        for t in roots:
            for a,g in vals[t][1]:
                assert g[i]==polyval([polyval(col,t) for col in C0],a)
        for a in range(16-r):
            for b in range(13-s):
                row0=[0]*208
                for j,col in enumerate(C0):
                    for k,e in enumerate(col):row0[13*(a+k)+b+j]=e
                rows.append(row0)
    assert len(rows)==220 and len(solve(rows)[1])==208
    print(f'PASS modulus {p}, c ascending {cn}, {ctr} site and signed-scale substitutions, {2*ctr} perturbed inputs rejected, rank 208/220')
if __name__=='__main__':
    check(31)
    check(67)

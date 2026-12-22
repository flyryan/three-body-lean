"""Physical positive-scale audit in rigorous ball arithmetic, independent of the compiled moments."""
from flint import arb as F, fmpq as rat, ctx
import sys, json
from pathlib import Path
from collections import Counter
from fractions import Fraction
from points import sample, cfg
ctx.prec=512
inv=lambda x:F(1)/x
def difference(y):
    return [(z-y[0]) for z in y[1:]]

def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0]))

def mass(r,h):
    # Solve the dense four by four force matrix. Never use its Pfaffian formula.
    x=(0,1,1+r,2+r)
    B=[[((j>i)-(j<i))*inv((x[i]-x[j])**2) if j!=i else 0 for j in range(4)] +
       [((2+r)*inv(2)+h-x[i])] for i in range(4)]
    for i in range(4):
        k=next((k for k in range(i,4) if 0 not in F(B[k][i])),None)
        if k is None:return
        B[i],B[k]=B[k],B[i]
        B[i]=[z*inv(B[i][i]) for z in B[i]]
        for j in range(4):
            if j!=i:B[j]=[(a-b*B[j][i]) for a,b in zip(B[j],B[i])]
    return [z[-1] for z in B]

def chart(r,e,h):
    X=(0,1,1+r,2+r)
    T=(0,e,1+e,1)
    m=mass(r,h)
    if m is None:return
    def force(t,n):
        a=[0]*4
        for j in range(4):
            for i in range(j):
                b=(t[j]-t[i])**n*inv((X[j]-X[i])**(n+2))
                a[i]+=m[j]*b
                a[j]-=m[i]*b
        return [z for z in a]
    return X,T,m,force

def jets(X,T,m,pitch,R,W,N=10,change=0):
    # d_k are Taylor columns in the three actual axes. For each pair
    # the inverse cube series C is defined by C^2 D^3 = 1, D(0)=1.
    Y=[(u+pitch*x) for x,u in zip(X,T)]
    zero=(0,0,0,0)
    d=[(X,zero,zero),(zero,Y,X)]
    pairs=[(i,j,inv(X[j]-X[i])) for j in range(4) for i in range(j)]
    nn=len(pairs)
    D=[[1] for _ in pairs]
    DD=[[1] for _ in pairs]
    cube=[[1] for _ in pairs]
    C=[[1] for _ in pairs]
    CC=[[1] for _ in pairs]
    comps=[]
    def prod(a,b,n):
        return sum(a[i]*b[n-i] for i in range(n+1))
    for n in range(1,N-1):
        acc=[[0]*4 for _ in range(3)]
        for z,(i,j,k) in enumerate(pairs):
            def diff(s,t):
                return d[s][t][j]-d[s][t][i]
            norm=sum(weight*sum(diff(s,t)*diff(n-s,t) for s in range(n+1))
                        for t,weight in enumerate((1,R,W)))
            D[z].append((k*k*norm))
            DD[z].append(prod(D[z],D[z],n))
            cube[z].append(prod(D[z],DD[z],n))
            sq=-sum(cube[z][i]*CC[z][n-i] for i in range(1,n+1))
            CC[z].append(sq)
            C[z].append((sq-sum(C[z][i]*C[z][n-i] for i in range(1,n)))*inv(2))
            for t in range(3):
                f=sum(diff(n-s,t)*C[z][s] for s in range(n+1))*k**3
                acc[t][i]+=m[j]*f
                acc[t][j]-=m[i]*f
        q=1-n*(n-1)//2
        if n==change:q+=1
        d.append(tuple(tuple((f+q*w)*inv(n*(n+1)) for f,w in zip(a,b))
                       for a,b in zip(acc,d[n])))
    rel=[[difference(col) for col in u] for u in d]
    return {j:sum(det(rel[k][0],rel[l][1],rel[j-k-l][2])
        for k in range(j-1) for l in range(1,j-k)) for j in range(3,N+1)}


def eqs(x,e,u):
    X,T,m,force=chart(x,e,u)
    E=(0,1,1,0)
    def split(c):
        a,b,d,g=c
        k=(b-a+g-d)/2
        j=d-b-x*k
        return k,j,(b-a-g+d)/2-e*j
    a,b,c=split(force(T,1))
    q,j,k=split(force(T,2))
    u,v,z=split(force(E,1))
    w,y,t=split(force([a+b for a,b in zip(T,E)],2))
    l=(t-k-split(force(E,2))[2])/2
    return 2*c*(35*j-24*(a+l))+k*(24*(z-1)-94*b)

def scalar(x):
    assert x.is_finite()
    return float(x.mid())

def close(tag,b,c,tol):
    delta=abs(scalar(b)-c)/max(abs(scalar(b)),1.e-10)
    assert b*c>0,(tag,scalar(b),c,delta)
    if delta>=tol: print('double precision outside threshold',tag,scalar(b),c,delta)
    return delta

def point(i,j,index,label):
    lo,hi,a,b=[rat(str(Fraction(str(z)))) for z in cfg['bounds']]
    n=cfg['n']
    r=lo+(hi-lo)*rat(2*i+1,2*n)
    t=a+(b-a)*rat(2*j+1,2*n)
    row=sample(float(r),float(t))[index]
    x=F(r)
    e=F(t/r/(1-abs(t)))
    ca,cb,cc=[eqs(x,e,u) for u in [1,-1,0]]
    A,B,C=(ca+cb)/2-cc,(ca-cb)/2,cc
    h=(-B+(1 if index else -1)*(B*B-4*A*C).sqrt())/(2*A)
    assert h>0 and 0 in eqs(x,e,h)
    X,T,m,force=chart(x,e,h)
    assert all(c>0 for c in m)
    k0=jets(X,T,m,0,1,1,5)[5]
    k1=jets(X,T,m,1,1,1,5)[5]
    pitch=k0/(k0-k1)
    a=jets(X,T,m,pitch,1,0,7)[7]
    b=jets(X,T,m,pitch,2,0,7)[7]/2
    R=1+a/(a-b)
    a=jets(X,T,m,pitch,R,0,8)[8]
    b=jets(X,T,m,pitch,R,1,8)[8]
    W=a/(a-b)
    assert W>0 and R>0,(i,j,W,R)
    det0=det(difference(X),difference(T),difference(force(T,1)))
    assert 0 not in det0
    A=jets(X,T,m,pitch,R,W)
    for z in range(3,9): assert 0 in A[z] and A[z].rad()<F('1e-70'),(z,A[z])
    D9=A[9]/(det0*R)
    D10=A[10]/(det0*R)
    for d in [D9,D10]:
        assert d.rel_accuracy_bits()>250
    # Diagnose the proposed separation and compare all raw signed readings.
    bound=8*D9+D10 if t>0 else -D9
    assert bound<0,(i,j,bound)
    err=max(close(k,v,row[k],1.e-4) for k,v in {0:h,1:pitch,2:R,3:W,5:D9,6:D10}.items())
    for a,b,c,d in [(1,0,0,5),(0,1,0,7),(0,0,1,8)]:
        assert 0 not in jets(X,T,m,pitch+a,R+b,W+c,d)[d]
    assert 0 not in jets(X,T,m,pitch,R,W,8,2)[7]
    return [i,j,index,label]+list(map(scalar,[x,e,h,pitch,R,W,D9,D10,bound]))+[err]

seen=set()
notes=[]
def audit(i,j,k,tag):
    if (i,j,k) in seen:return
    seen.add((i,j,k))
    notes.append(point(i,j,k,tag))
for l in open('pilot.log'):
    if l.startswith('box'):
        i,j,k,_=map(int,l.split()[1:])
        for a in range(2):
            for b in range(2):audit(i+a,j+b,k,'cross')
    elif l.startswith('row'):
        status,count,score,i,j,k=map(int,l.split()[1:])
        if status>=64:audit(i,j,k,'failure' if status>=96 else 'min')
print(Counter(a[3] for a in notes), len(notes)*4,'changes rejected',max(a[-1] for a in notes))
Path('direct.json').write_text(json.dumps(notes,indent=1)+'\n')

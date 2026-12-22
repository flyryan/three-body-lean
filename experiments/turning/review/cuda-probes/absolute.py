"""Check signed absolute particle jets without a moment expansion.
All fields use residues of the ordered edge formulas, not an order on F_p.
"""
from collections import Counter
from itertools import permutations
from pathlib import Path
import hashlib
import json
import mmap
import sys

def inv(a):
    return pow(a,-1,p)

def difference(y):
    return [(z-y[0])%p for z in y[1:]]

def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0]))%p

def mass(r,h):
    # Solve the dense four by four force matrix. Never use its Pfaffian formula.
    x=(0,1,1+r,2+r)
    B=[[((j>i)-(j<i))*inv((x[i]-x[j])**2) if j!=i else 0 for j in range(4)] +
       [((2+r)*inv(2)+h-x[i])%p] for i in range(4)]
    for i in range(4):
        k=next((k for k in range(i,4) if B[k][i]%p),None)
        if k is None:return
        B[i],B[k]=B[k],B[i]
        B[i]=[z*inv(B[i][i])%p for z in B[i]]
        for j in range(4):
            if j!=i:B[j]=[(a-b*B[j][i])%p for a,b in zip(B[j],B[i])]
    return [z[-1] for z in B]

def chart(r,e,h):
    X=(0,1,1+r,2+r)
    T=(0,e,1+e,1) if e!=p else (0,1,1,0)
    m=mass(r,h)
    if m is None:return
    def force(t,n):
        a=[0]*4
        for j in range(4):
            for i in range(j):
                b=(t[j]-t[i])**n*inv((X[j]-X[i])**(n+2))%p
                a[i]+=m[j]*b
                a[j]-=m[i]*b
        return [z%p for z in a]
    return X,T,m,force

def jets(X,T,m,pitch,R,W,N=10,change=0):
    # d_k are Taylor columns in the three actual axes. For each pair
    # the inverse cube series C is defined by C^2 D^3 = 1, D(0)=1.
    Y=[(u+pitch*x)%p for x,u in zip(X,T)]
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
        return sum(a[i]*b[n-i] for i in range(n+1))%p
    for n in range(1,N-1):
        acc=[[0]*4 for _ in range(3)]
        for z,(i,j,k) in enumerate(pairs):
            def diff(s,t):
                return d[s][t][j]-d[s][t][i]
            norm=sum(weight*sum(diff(s,t)*diff(n-s,t) for s in range(n+1))
                        for t,weight in enumerate((1,R,W)))
            D[z].append((k*k*norm)%p)
            DD[z].append(prod(D[z],D[z],n))
            cube[z].append(prod(D[z],DD[z],n))
            sq=-sum(cube[z][i]*CC[z][n-i] for i in range(1,n+1))%p
            CC[z].append(sq)
            C[z].append((sq-sum(C[z][i]*C[z][n-i] for i in range(1,n)))*inv(2)%p)
            for t in range(3):
                f=sum(diff(n-s,t)*C[z][s] for s in range(n+1))*k**3%p
                acc[t][i]+=m[j]*f
                acc[t][j]-=m[i]*f
        q=1-n*(n-1)//2
        if n==change:q+=1
        d.append(tuple(tuple((f+q*w)*inv(n*(n+1))%p for f,w in zip(a,b))
                       for a,b in zip(acc,d[n])))
    rel=[[difference(col) for col in u] for u in d]
    return {j:sum(det(rel[k][0],rel[l][1],rel[j-k-l][2])
        for k in range(j-1) for l in range(1,j-k))%p for j in range(3,N+1)}

def inspect(r,e,row,counts):
    h,pl,P,A,D,R,W,v9,v10,last=row
    X,T,m,force=chart(r,e,h)
    assert h and min(m)
    Y=[z+pl*x for z,x in zip(T,X)]
    Z=force(Y,1)
    vol=det(difference(X),difference(Y),difference(Z))
    assert vol and A*D*R*W%p
    V=jets(X,T,m,pl,R,W)
    assert all(V[j]==0 for j in range(3,9)),(p,r,e,h,V,row)
    assert V[9]==v9*vol*R%p and V[10]==v10*vol*R%p,(p,r,e,h,V,row,vol)
    counts['accepted']+=1
    for tag,position in [('pitch',0),('scale',1),('width',2)]:
        pars=[pl,R,W]
        pars[position]=(pars[position]+1)%p
        if pars[1]==0:pars[1]=2
        j=5 if position==0 else 6+position
        v=jets(X,T,m,*pars,N=j)
        assert v[j]!=0,(p,r,e,h,tag,row,v)
        counts[tag+' errors']+=1
    assert (-v9*vol*R%p!=V[9]) or (-v10*vol*R%p!=V[10])
    counts['sign errors']+=1

def verify(prime,limit):
    global p
    p=prime
    name='result'+str(p)
    stats=json.loads(Path(name+'.json').read_text())
    file=Path(name+'.bin')
    assert hashlib.file_digest(file.open("rb"),'sha256').hexdigest()==stats['digest']
    fs=file.open('rb')
    a=memoryview(mmap.mmap(fs.fileno(),0,access=mmap.ACCESS_READ)).cast('I')
    counts=Counter()
    n=0
    take={15:0,16:0,17:0}
    for k in range(p*(p-3)):
        r=k//p+1
        e=k%p
        i=k*23
        if a[i]==3 or a[i+1] in (10,13) or a[i+12] in (10,13):
            counts['exceptional']+=1
        for j in (1,12):
            code=a[i+j]
            if code not in take or take[code]>=limit:continue
            # Spread generic controls across the whole table.
            if code==15 and (k*217%max(1,p*(p-3)//limit))>1:continue
            row=list(a[i+j+1:i+j+11])
            inspect(r,e,row,counts)
            take[code]+=1
        if min(take.values())>=limit:break
    assert min(take.values())>0
    print(p,take,dict(counts),flush=True)

if __name__=='__main__':
    verify(67,24)
    verify(1021,64)

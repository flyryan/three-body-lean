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
    x=(0,1,1+r,1+r+last)
    B=[[((j>i)-(j<i))*inv((x[i]-x[j])**2) if j!=i else 0 for j in range(4)] +
       [(h-x[i])%p] for i in range(4)]
    for i in range(4):
        k=next((k for k in range(i,4) if B[k][i]%p),None)
        if k is None:return
        B[i],B[k]=B[k],B[i]
        B[i]=[z*inv(B[i][i])%p for z in B[i]]
        for j in range(4):
            if j!=i:B[j]=[(a-b*B[j][i])%p for a,b in zip(B[j],B[i])]
    return [z[-1] for z in B]

def chart(r,e,h):
    X=(0,1,1+r,1+r+last)
    T=(0,0,1,1+e) if e!=p else (0,0,0,1)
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

def coefficients(r,e,g,h,code,slot):
    global last
    last=g
    X,T,m,force=chart(r,e,h)
    if min(m)==0 or (g==1 and (2*h-(r+2))%p==0):
        assert code==3
        return
    # Interpolate volume at order five without using the projected-force formulas.
    def d5(x):
        return jets(X,T,m,x,1,0,5)[5]
    b=d5(0)
    a=(d5(1)-b)%p
    if not a:
        assert code==3
        counts['P=0']+=1
        return
    pl=-b*inv(a)%p
    assert d5(pl)==0 and d5(pl+1)
    Z=force([u+x*pl for u,x in zip(T,X)],1)
    vol=det(difference(X),difference(T),difference(Z))
    assert vol
    if code!=3:
        assert pl==slot[1]
    def high(t,w,k=10):
        J=jets(X,T,m,pl,t,w,k)
        assert all(J[i]==0 for i in range(3,7)),(r,e,g,h,t,w,J)
        return {i:J[i]*inv(vol*t)%p for i in range(7,k+1)}
    def refine(t,w):
        assert t*w%p
        J=high(t,w,15)
        assert all(J[i]==0 for i in range(7,11)),(p,code,r,e,g,h,pl,t,w,J)
        idx=next((i for i in range(11,16) if J[i]),16)
        out.append((r,e,g,h,pl,t,w,idx,code))
        counts['nonzero at '+str(idx)]+=1
        if idx>=12:print('passed eleven',p,out[-1],J,flush=True)
    if code==18:
        t,w=slot[5:7]
        refine(t,w)
        assert high(t% (p-1)+1,w,7)[7] and high(t,w+1,8)[8]
        counts['regular alters']+=3
        return
    # Direct raw volumes on six inputs recover the quadratics in t,w.
    M=[high(t,w) for t,w in [(1,0),(2,0),(3,0),(1,1),(2,1),(1,2)]]
    poly={}
    for i in range(7,11):
        u,v,z,d,f,k=(Y[i] for Y in M)
        l=(z-2*v+u)*inv(2)%p
        s=(k-2*d+u)*inv(2)%p
        j=(f-d-v+u)%p
        b=(v-u-3*l)%p
        c=(d-u-j-s)%p
        poly[i]=((u-b-l)%p,b,c,l,j,s)
    assert not any(poly[7][2:]+poly[8][3:]+poly[9][5:])
    def val(i,t,w):
        a,b,c,d,f,h=poly[i]
        return (a+b*t+c*w+d*t*t+f*t*w+h*w*w)%p
    K=high(13,7)
    assert all(val(i,13,7)==K[i] for i in K)
    counts['interpolated']+=1
    if code==10:assert not any(poly[7])
    if code==13:assert poly[7][1] and not poly[8][2] and not val(8,slot[5],0)
    for t in range(1,p):
        if val(7,t,0):continue
        if poly[8][2]:
            ww=[(-val(8,t,0)*inv(poly[8][2]))%p]
        elif val(8,t,0):continue
        else:ww=range(1,p)
        for w in ww:
            if not w or val(9,t,w) or val(10,t,w):continue
            refine(t,w)

def run(prime):
    global p, counts, out
    p=prime
    stats=json.loads(Path(f'result{p}.json').read_text())
    source=Path(f'result{p}.bin')
    assert hashlib.file_digest(source.open("rb"),'sha256').hexdigest()==stats['digest']
    counts=Counter()
    out=[]
    with source.open('rb') as f:
        view=memoryview(mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)).cast('I')
        for code in [18,10,13,3]:
            for record in stats['slot'+str(code)]:
                r,e,g=record[:3]
                i=((g-1)*(p*p-1)+(r-1)*(p+1)+e)*23
                if code==3:
                    assert view[i]==3
                    for h in range(p):
                        coefficients(r,e,g,h,code,None)
                else:
                    h=record[-1]
                    j=next(j for j in (i+1,i+12) if view[j]==code and view[j+1]==h)
                    coefficients(r,e,g,h,code,list(view[j+1:j+11]))
            counts['code'+str(code)]=len(stats['slot'+str(code)])
            print('prime',p,'finished',code,counts,flush=True)
    Path(f'pass{p}.json').write_text(json.dumps(out)+'\n')

for prime in sys.argv[1:]:run(int(prime))

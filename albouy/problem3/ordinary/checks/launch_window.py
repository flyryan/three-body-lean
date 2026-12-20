"""Exact rank witnesses for ordinary Newtonian launches. Python standard library.
Independent implementation of a bounded-degree test suggested by
S. Ernst, R20a-jet §§2,6 and R24 §§7–8, commit 5358a6f57ece08c393aeb282a3efa200ffa5bb39.
This code computes LOWER bounds. The upper bounds use the specified exact identities.
"""
from itertools import combinations_with_replacement
from math import comb, isqrt
import argparse

# Standard masses 1,1,3 or scalene masses 2,3,5. G=1. X=q2-q1, Y=2q3-q1-q2.
# Ordinary Taylor coefficients, through order last, in a prime field.
def jets(X0,Y0,U0,V0,last,p,masses):
    m,little,M=masses
    assert p>last+2 and p>13 and all(p%k for k in range(2,isqrt(p)+1))
    half=(p+1)//2
    def mul(a,b,n):
        return sum(a[j]*b[n-j] for j in range(n+1))%p
    def dot(a,n):
        return sum(mul(v,v,n) for v in a)%p
    X,Y,U,V=([[r%p] for r in c] for c in (X0,Y0,U0,V0))
    Z=[[[(Y0[k]+s*X0[k])*half%p] for k in range(3)] for s in (-1,1)]
    # Lambda = |D|^-3 solves 2 a Lambda' + 3 a' Lambda=0, a=D.D.
    A=[[],[],[]]; B=[[],[],[]]
    for n in range(last):
        for i,D in enumerate([X,*Z]):
            a,b=A[i],B[i]
            a.append(dot(D,n))
            if n==0:
                d=(X0, [Y0[k]-X0[k] for k in range(3)], [Y0[k]+X0[k] for k in range(3)])[i]
                sq=sum(u*u for u in d)
                assert isqrt(sq)**2==sq>0
                dist=isqrt(sq)*(1 if i==0 else half)%p
                assert a[0]==dist**2%p
                b.append(pow(dist,-3,p))
            else:
                b.append((-sum((2*n+j)*a[j]*b[n-j] for j in range(1,n+1))*pow(2*n*a[0],-1,p))%p)
        inv=pow(n+1,-1,p)
        for j in range(3):
            b,l,r= (mul(B[i],d[j],n) for i,d in enumerate([X,*Z]))
            U[j].append(inv*(-(m+little)*b+M*(l-r))%p)
            V[j].append(inv*((m-little)*b-(2*m+M)*r-(2*little+M)*l)%p)
            X[j].append(inv*U[j][n]%p)
            Y[j].append(inv*V[j][n]%p)
            for i,s in enumerate((-1,1)):
                Z[i][j].append((Y[j][-1]+s*X[j][-1])*half%p)
    return X+Y+U+V

def rank(data,degree,p,twice):
    # A packed polynomial product is an integer product with integer coefficient slots
    # longer than log2(N*(p-1)^2), before reducing each slot mod p.
    N=len(data[0])
    slot=(N*(p-1)**2).bit_length()
    mask=(1<<slot)-1
    def pack(a):
        return sum(x<<(slot*i) for i,x in enumerate(a))
    def split(t):
        return [((t>>(slot*n))&mask)%p for n in range(N)]
    if twice:
        data=data+[[x*pow(2,n,p)%p for n,x in enumerate(a)] for a in data]
    columns=[pack(a) for a in data]
    pivots={}
    counts=[]
    cache={():1}
    for d in range(degree+1):
        for indices in combinations_with_replacement(range(len(data)),d):
            v=split(cache[indices[:-1]]*columns[indices[-1]] if d else 1)
            if d<degree: cache[indices]=pack(v)
            for i in range(N):
                if not v[i]: continue
                w=pivots.get(i)
                if w is None:
                    r=pow(v[i],-1,p)
                    pivots[i]=[x*r%p for x in v]
                    break
                a=v[i]
                v[i:]=[(x-a*y)%p for x,y in zip(v[i:],w[i:])]
        counts.append(len(pivots))
    return counts, max(pivots)

def tensor(dim):
    return sum((v-(dim[i-1] if i else 0))*dim[-1-i] for i,v in enumerate(dim))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--prime",type=int,default=1009)
    parser.add_argument("--degree",type=int,default=2)
    parser.add_argument("--sample",default="")
    args=parser.parse_args()
    p=args.prime; d=args.degree
    # The variable list is compressed only for the two symmetric controls.
    for name,X,Y,U,V,ind in [
        ("axial",[6,0,0],[0,8,0],[1,0,0],[0,2,3],[0,4,5,6,10,11]),
        ("tilted",[6,0,0],[0,8,0],[1,1,0],[0,2,3],list(range(12))),
        ("scalene",[6,0,0],[6,16,0],[1,1,0],[0,2,3],list(range(12))),
        ("radial",[13,0,0],[0,0,0],[2,0,0],[0,0,0],[0,6])]:
        if args.sample and name not in args.sample.split(","): continue
        def exact(twice):
            n=len(ind)*(1+twice)
            def mon(k): return comb(n+k,k) if k>=0 else 0
            if name=="radial":
                assert d<=2
                return mon(d)-twice*mon(d-2)
            # Only the angular momentum generators through degree 3.
            assert d<=3
            return mon(d)-(1 if name=="axial" else 3)*(1+twice)*mon(d-2)
        N=exact(1)+6
        J=jets(X,Y,U,V,N-1,p,(2,3,5) if name=='scalene' else (1,1,3))
        c=[J[i] for i in ind]
        one,a=rank(c,d,p,False)
        pair,b=rank(c,d,p,True)
        print(f"{name} p={p} d={d} prefixes={one} last={a} pair={pair} last={b} separate={tensor(one)} mixed={tensor(one)-pair[-1]}",flush=True)
        assert one[-1]==exact(0) and pair[-1]==exact(1)
    print("PASS exact modular lower bounds meet the stated upper bounds")

if __name__=="__main__": main()

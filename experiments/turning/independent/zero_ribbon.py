"""Check the Ribbon jets with an independent Cartesian Newton recurrence.

Only the Lean monomial and multiplier lists are read.  We compute the
central pencil, recover all moments by determinants, and check the
finite field certificates as polynomial identities, not point tests.
"""
from ast import literal_eval
from pathlib import Path
from itertools import combinations,product
from math import prod
from functools import lru_cache
import re
exec((Path(__file__).with_name('half_chart.py').read_text()).split('def flight(')[0])
D=Path(__file__).resolve().parents[1]
SITES=D.parents[1]/'albouy/Wintner/uneven/masses/spacing/profiles/finite/sites'
p=67
pairs=list(combinations(I,2))
G=[[0 if i==j else inv(X[j]-X[i]) for j in I] for i in I]
A=[[G[i][j]**2*(1 if i<j else -1)%p for j in I] for i in I]
f,pv=solve([r+[1,-X[i]] for i,r in enumerate(A)])
assert pv==list(I)
B,C=zip(*[r[4:] for r in f])
assert B==(55,4,42,33) and C==(38,55,1,37)
def mix(a,b,c,d):
    return tuple((a*x+c*y)%p for x,y in zip(b,d))
def force(M,U,V,i,j):
    return [sum(m*A[s][r]*pow((U[r]-U[s])*G[s][r],i,p)*
                pow((V[r]-V[s])*G[s][r],j,p)
                for r,m in enumerate(M) if s!=r)%p for s in I]
def basis0(t,flip=False):
    if flip:return (0,0,t,1),(0,0,-1,0)
    return (0,0,1,t),(0,0,0,1)
def weights(t,h,l=1,flip=False):
    T,W=basis0(t,flip)
    M=mix(h,B,l,C)
    assert force(M,T,W,0,0)==[(h-l*x)%p for x in X]
    def obs(i,j):
        f=force(M,T,W,i,j)
        return [u*inv(2)%p for u in (det(f,T,W),det(X,f,W),det(X,T,f))]
    U,V,P=obs(1,0)
    _,E,K=obs(2,0)
    J=(24*(obs(0,1)[2]-l)-94*V)%p
    N=(35*E-24*(U+obs(1,1)[2]))%p
    return P,K,J,N,T,M
def jets(M,l,Y,Z):
    """Determine the mechanics from unprojected inverse cubes."""
    D0=det(X,Y,Z)
    assert D0
    v={13:l}
    t=(SITES/'LineRibbon/Table.lean').read_text()
    for address,q in re.findall(r'\| (\d+) => triple ([^\n]+)',t):
        a=int(address)
        if a<=2:continue
        i=j=0
        while a%2==0:a//=2;i+=1
        while a%3==0:a//=3;j+=1
        assert a==1
        f=force(M,Y,Z,i,j)
        k=[z*inv(D0)%p for z in (det(f,Y,Z),det(X,f,Z),det(X,Y,f))]
        assert not (i==2 and j==0 and k[2])
        for s,z in zip(re.findall(r'\d+',q),k):
            if int(s):v[int(s)]=z
    return v
forms={}
for file in ('Six','Seven','Eight','Nine','Ten'):
    for name,q in re.findall(r'def (\w+) : Form := (\[.*?\])\s*\n\s*lemma',(SITES/'LineRibbon'/f'{file}.lean').read_text(),re.S):
        forms[name]=literal_eval(q)
assert len(forms)==17
def calc(v,gain=1):
    f={}
    for name,terms in forms.items():
        k=1 if name[0] in 'bf' and name!='f10' or name[0]=='e' else 2 if name[0]=='c' else 0
        value=0
        for z,L in terms:
            e=k-sum(t>=61 for t in L)
            assert e>=0
            value+=z*prod(v[t] for t in L)*gain**e
        f[name]=value%p
    return f
def indices(f,n):
    s,b,v,z,u=(f[c] for c in ('s7','b7','v8','f8','u8'))
    D=b*v-z*s
    a,b1,c,d,e=(f[c+str(n)] for c in 'abcde')
    ans=u*(a*b*b-b1*b*s+c*s*s)+(e*s-d*b)*D
    return ans%p if n==9 else (ans*u+f['f10']*D*D)%p
@lru_cache(None)
def regular(t,h,l=1,flip=False):
    P,K,J,N,T,M=weights(t,h,l,flip)
    if not P:return None
    Y=mix(P,T,-K*inv(2),X)
    Z=force(M,Y,Y,1,0)
    assert det(X,Y,Z)==2*P**3%p
    v=jets(M,l,Y,Z)
    a=calc(v)
    g=(2*P*N+K*J)%p
    assert (2*a['h6']+g)%p==0
    return g,indices(a,9),indices(a,10)

def fly(m,l,y,a,r,w):
    # No projection, and independently solve inverse-square roots
    # from  (squared distance)^3 * (force coefficient)^2 = 1.
    S=[[X,[0]*4],[[0]*4,y],[[0]*4,X]]
    ds={(i,j):[(X[j]-X[i])**2] for i,j in pairs}
    rs={(i,j):[inv((X[j]-X[i])**3)] for i,j in pairs}
    def con(A,B,n):
        return [sum(x*B[k-i] for i,x in enumerate(A[:k+1]) if k-i<len(B))%p for k in range(n+1)]
    for k in range(1,9):
        out=[[0]*4 for _ in S]
        for (i,j),d in ds.items():
            z=rs[i,j]
            U=[[(zt[j]-zt[i])%p for zt in c] for c in S]
            d.append(sum(h*sum(f*g for f,g in zip(u,reversed(u))) for h,u in zip((1,r,w),U))%p)
            d3=con(con(d,d,k),d,k)
            z.append(-con(d3,con(z,z,k),k)[k]*inv(2*z[0]*d3[0])%p)
            assert con(d3,con(z,z,k),k)==[1]+[0]*k
            for b,u in enumerate(U):
                F=con(z,u,k)[k]
                out[b][i]+=m[j]*F
                out[b][j]-=m[i]*F
        for c,b in enumerate(S):
            b.append([a*((1-k*(k-1)//2)*l*b[k][i]+out[c][i])*inv(k*(k+1))%p for i in I])
    return [sum(det(S[0][i],S[1][j],S[2][u-i-j]) for i in range(u-1)
        for j in range(1,u-i))%p for u in range(5,11)]
def compare():
    seen=bad=0
    for t,h,l,flip in product((0,1,4,9,60),(-3,0,1,7),(0,1),(False,True)):
        P,K,J,N,T,M=weights(t,h,l,flip)
        if not P:continue
        Y=mix(P,T,-K*inv(2),X)
        Z=force(M,Y,Y,1,0)
        v=jets(M,l,Y,Z)
        f=calc(v)
        D=det(X,Y,Z)
        for a,r,w in [(1,1,0),(9,2,1),(13,49,-8)]:
            u=a*a
            def quad(n):
                return sum(f[c+str(n)]*d for c,d in zip('abcde',(u*u,r*u,r*r,u*w,r*w)))+f.get('f'+str(n),0)*w*w
            pred=[0,u*f['h6'],a*(u*f['s7']+r*f['b7']),u*(u*f['v8']+r*f['f8']+w*f['u8']),a*quad(9),u*quad(10)]
            F=fly(M,l,Y,a,r,w)
            for n,(z,b,C_) in enumerate(zip(F,pred,[1,480,4800,201600,33868800,812851200]),5):
                assert (z*C_-D*r*b)%p==0,(t,h,l,flip,a,n,z*C_%p,D*r*b%p)
                seen+=1
                if z:
                    assert (z*C_+D*r*b)%p and (2*z*C_-D*r*b)%p
                    bad+=2
    print('PASS',seen,'raw Newton volume coefficients,',bad,'sign and scale alterations rejected')

basis=lru_cache(None)(basis)
def interpolate():
    # Grid avoids all zero denominators in the true physical basis.
    ts=[];rows=[]
    for t in range(60):
        points=[]
        for h in range(45):
            z=regular(t,h)
            if z:points.append((h,z))
            if len(points)==20:break
        if len(points)<20: continue
        ts.append(t)
        H,vals=zip(*points)
        rows.append([fit(H,V) for V in zip(*vals)])
        if len(ts)==31:break
    assert len(ts)==31
    pol=[{} for j in range(3)]
    for j in range(3):
        for b in range(20):
            for a,c in enumerate(fit(tuple(ts),[r[j][b] for r in rows])):
                if c:pol[j][a,b]=c
    dims=[tuple(max(k[i] for k in f) for i in (0,1)) for f in pol]
    assert dims==[(3,2),(24,13),(27,16)],dims
    for t,h in product(range(31,67),range(41,50)):
        z=regular(t,h)
        if z:
            assert z==tuple(eval2(f,t,h) for f in pol)
    return pol
def load_cert(title,name):
    s=(SITES/'LineRecast'/f'{title}.lean').read_text().split(f'def {name} : Proof := ⟨')[1].split('⟩')[0]
    return [{(k%60,k//60):v for k,v in f} for f in literal_eval('['+s+']')]
def mul(f,g):
    d={}
    for (a,b),x in f.items():
        for (c,e),y in g.items():
            i=(a+c,b+e)
            d[i]=(d.get(i,0)+x*y)%p
    return {k:v for k,v in d.items() if v}
def total(P,Q):
    d={}
    for f,g in zip(P,Q):
        for i,u in mul(f,g).items():d[i]=(d.get(i,0)+u)%p
    return {k:v for k,v in d.items() if v}
def eval2(f,t,h):return sum(z*pow(t,i,p)*pow(h,j,p) for (i,j),z in f.items())%p
def certify():
    P=interpolate()
    Q=load_cert('Finite','affine')
    f={(0,0):1}
    for i in range(8):
        for a in (0,2,4,-7):f=mul(f,{(1,0):1,(0,0):-a})
    assert total(P,Q)==f
    terms=sum(map(len,Q))
    assert terms==883
    bad=0
    for i,q in enumerate(Q):
        for k,z in list(q.items())[::15]:
            q[k]+=1
            assert total(P,Q)!=f
            q[k]=z
            bad+=1
    print('PASS full 67-polynomial identity, bidegrees',(3,2),(24,13),(27,16),terms,'terms,',bad,'damaged certificates rejected')
cases=[(0,-8,False),(2,3,False),(4,-8,False),(-7,23,False),(0,7,True)]
def special():
    for t,h,flip in cases+[(None,None,None)]:
        pole=t is None
        Q=load_cert('Pole','pole') if pole else load_cert('Residues','unbounded' if flip else 'site'+str(t%p))
        fun=(lambda z:regular(z,1,0)) if pole else (lambda z:regular(t,z,1,flip))
        points=[(z,fun(z)[:2]) for z in range(47) if fun(z)]
        H,vals=zip(*points)
        P=[{(a,0):s for a,s in enumerate(fit(H,f)) if s} for f in zip(*vals)]
        assert total(P,Q)==({(0,0):1} if pole else {(1,0):1,(0,0):(-h)%p}),(t,h,total(P,Q))
    print('PASS five isolated directions and the pole of the mass ratio')

def singular():
    # Keep the designated pitch fixed while varying direction and enforcing
    # order five. Then take a rational limit by common-order cancellation,
    # independently of the two-point formula in the proof.
    def lead(F):
        u=fit(tuple(range(len(F))),F)
        assert not any(u[-4:])
        return next(((k,y) for k,y in enumerate(u) if y),(100,0))
    for (t,h,flip),(eQ,ep,target) in zip(cases,[(21,16,63),(52,15,17),(64,24,26),(47,8,22),(26,53,65)]):
        P,K,J,N,T,M=weights(t,h,1,flip)
        y=N*inv(J)%p
        assert J==eQ and y==ep and not P and not K
        if t!=-7:
            slopes=[(T[j]-T[i])*G[i][j]%p for i,j in pairs if M[i]*M[j]]
            assert len(set(slopes))==1
        samples=[]
        for dx in range(40):
            u,v,_,_,T,_=weights(t+dx,1,0,flip)
            c,d,*_=weights(t+dx,0,1,flip)
            k=(v+2*y*u)%p
            m=mix(-d-2*y*c,B,k,C)
            Y=mix(1,T,y,X)
            Z=force(m,Y,Y,1,0)
            assert det(X,Y,force(m,Y,Y,2,0))==0
            samples.append((m,k,Y,Z,det(X,Y,Z)))
        k=samples[0][1]
        g,coef=lead([b[-1] for b in samples])
        assert g>0 and coef and k
        assert samples[0][0]==mix(k,M,0,X)
        v={13:1}
        for address,q in re.findall(r'\| (\d+) => triple ([^\n]+)',(SITES/'LineRibbon/Table.lean').read_text()):
            a=int(address)
            if a<=2:continue
            i=j=0
            while a%2==0:a//=2;i+=1
            while a%3==0:a//=3;j+=1
            def parts(m,k,Y,Z,D0):
                f=force(m,Y,Z,i,j)
                return det(f,Y,Z),det(X,f,Z),det(X,Y,f)
            for c,(s,F) in enumerate(zip(re.findall(r'\d+',q),zip(*(parts(*b) for b in samples)))):
                if not int(s):continue
                d,z=lead(F)
                z=z*inv(k**(j+(c<2)))%p
                if t==-7 and i+j>=3:
                    u=z*inv(2*k) if d==0 else 0
                else:
                    assert d>=g,(t,i,j,c,d,g)
                    u=z*inv(coef) if d==g else 0
                v[int(s)]=u%p
        q=calc(v,int(t!=-7))
        assert q['h6']==0 and indices(q,9)==target,(t,q['h6'],indices(q,9),target)
        print('PASS singular limit',('infinity' if flip else t),'multiplicity',g,'short',target)
if __name__=='__main__':
    compare()
    certify()
    special()
    singular()

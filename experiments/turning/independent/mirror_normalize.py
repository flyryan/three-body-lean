"""Physical normalization and saturated-direction checks for the mirror pencil.
Run from the private review directory using python-flint 0.9.0.
"""
from mirror_eleven import Q,I,pairs,base,volume,det,product
from functools import lru_cache
T0=(Q(0),Q(0),Q(1),Q(1))
E=(Q(0),Q(1),Q(1),Q(0))
zero=(Q(0),)*4

def lin(x,y,a,b):
    return tuple(a*i+b*j for i,j in zip(x,y))

def moment(X,m,*args):
    def pull(i):
        def entry(j):
            dx=X[j]-X[i]
            w=m[j]*dx/abs(dx)**3
            for a in args:w*=((a[j]-a[i])/dx)
            return w
        return sum(entry(j) for j in I if i!=j)
    return tuple(pull(i) for i in I)

def chart(X,m,T,E):
    def co(*args):
        w=moment(X,m,*args)
        return tuple(det(*[w if j==i else t for j,t in enumerate((X,T,E))])/det(X,T,E) for i in range(3))
    U,V,P=co(T)
    K=co(T,T)[2]
    G=2*P*(35*co(T,T)[1]-24*(U+co(T,E)[2]))+K*(24*(co(E)[2]-1)-94*V)
    return P,K,G
def ordered(c):
    return tuple(c[i]-c[0] for i in I)

def conv(x,y,n):
    return [sum(x[i]*y[j-i] for i in range(j+1)) for j in range(n+1)]

def ledger(X,m,ell,a,p,delta,t,g):
    # Follow the unreduced ledger equations directly. J is obtained from J^2 D^3 = 1.
    X=lin(X,zero,2,0)
    m=lin(m,zero,8*ell*a,0)
    l=ell*a
    L=lin(X,(0,0,delta,t),p,1)
    A=[[X,zero],[zero,L],[zero,X]]
    J={(i,j):[abs(X[j]-X[i])**-3] for i,j in pairs}
    for n in range(1,10):
        pull=[[Q(0)]*4 for _ in range(3)]
        for i,j in pairs:
            b=[[v[j]-v[i] for v in row] for row in A]
            D=[x+y+g**2*z for x,y,z in zip(*(conv(c,c,n) for c in b))]
            D3=conv(D,conv(D,D,n),n)
            f=J[i,j]
            f.append(Q(0))
            a0=conv(conv(f,f,n),D3,n)[-1]
            f[-1]=-a0/(2*f[0]*D3[0])
            assert not conv(conv(f,f,n),D3,n)[-1]
            for c,db in zip(pull,b):
                w=conv(f,db,n)[-1]
                c[i]+=w*m[j]
                c[j]-=w*m[i]
        for c,b in zip(A,pull):
            c.append(tuple((u+l*(1-n*(n-1)//2)*v)/(n*(n+1)) for u,v in zip(ordered(b),c[n])))
    def coef(n):
        return sum(det(A[0][i],A[1][j],A[2][n-i-j]) for i in range(n-1) for j in range(1,n-i))
    return tuple(coef(n) for n in range(5,12))

def compare():
    cases=rows=bad=faces=lost=tiny=0
    for r,h in product([Q(1,5),Q(1,2),Q(11,14),Q(1),Q(5,4),Q(3,2)],[Q(-1,33),Q(1,32)]):
        X,m,_,_,_,_=base(r,h,Q(0))
        for e,missing,factor in [(1/r,3,2/r**2*(1-(1+r)**-2+r/(2+r)**3)),(1/(r+2),2,2/(2+r)**2*((r+2)/r**3-(1+r)**-2-1))]:
            for s in (1,-1):
                T=lin(T0,E,1,s*e)
                j=missing if s==1 else 3-missing
                P,K,G=chart(X,m,T,E)
                assert P==s*factor*m[j]
                keep=[i for i in I if i!=j]
                a,b,c=keep
                assert (T[b]-T[a])*(X[c]-X[a])==(T[c]-T[a])*(X[b]-X[a])
                assert (T[j]-T[a])*(X[c]-X[a])!=(T[c]-T[a])*(X[j]-X[a])
                faces+=1
                m0=base(r,Q(0),Q(0))[1]
                hh=-h*m0[j]/(m[j]-m0[j])
                m1=base(r,hh,Q(0))[1]
                assert not m1[j] and chart(X,m1,T,E)==(0,0,0)
                lost+=1
        Pinf,Kinf,Ginf=chart(X,m,E,T0)
        assert Ginf
        for e in [Q(1,3),Q(-2,3),Q(-1),Q(0),1/r,-1/(2+r)]:
            T=lin(T0,E,1,e)
            P,K,G=chart(X,m,T,E)
            if not P:continue
            if e:
                assert chart(X,m,lin(E,T0,1,1/e),T0)==(-P/e**2,-K/e**3,-G/e**3)
            Y=lin(X,T,-K/2,P)
            scale=det(X,Y,moment(X,m,Y))
            assert scale
            for a,ell,d,g in [(Q(2),Q(3,4),Q(5,7),Q(4,5)),(Q(-3,5),Q(7,2),Q(-7,8),Q(-2))]:
                C=a*ell
                k=d*e
                delta=d-r*k
                t=d-(2+r)*k
                p=(k-K*d/(2*P))/2
                assert (2+r)*delta-r*t==2*d and delta-t==2*k
                raw=ledger(X,m,ell,a,p,delta,t,g)
                R=(d/(2*C*P))**2
                W=(g/C)**2
                v=volume(r,h,e,R,W)
                for n,(s,b) in enumerate(zip(raw,v),5):
                    assert s*C**(2-n)*P==4*d*R*scale*b
                    rows+=1
                assert not raw[0]
                changed=ledger(X,m,ell,a,p+1,delta,t,g)
                assert changed[0]
                assert any(s*C**(1-n)*P!=4*d*R*scale*b for n,(s,b) in enumerate(zip(raw,v),5))
                bad+=2
                if all(x>0 for x in m):tiny+=1
                cases+=1
        g=[chart(X,m,lin(T0,E,1,Q(i)),E)[2] for i in range(5)]
        assert g[3]-3*g[2]+3*g[1]-g[0]==-6*Ginf
        assert g[4]-3*g[3]+3*g[2]-g[1]==-6*Ginf
    print('PASS physical ledger',cases,'including positive masses',tiny,'rows',rows,'wrong-pitch / rescaling controls',bad)
    print('PASS exceptional lines',faces,'omitted masses',lost,'infinity-chart limits',12)
if __name__=='__main__':compare()

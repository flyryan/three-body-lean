"""Independent half-shear test via actual adjacent-position columns and Newton series."""
from flint import fmpq as Q
from itertools import product,combinations

def take(w):
    return tuple(b-a for a,b in zip(w,w[1:]))

def det(x,y,z):
    return sum(x[j]*(y[j-2]*z[j-1]-z[j-2]*y[j-1]) for j in range(3))

def geometry(r,e):
    u=1+r
    v=u+1
    X=[Q(0),Q(1),u,v]
    Y=[Q(0),e,1+e,Q(1)]
    E=[Q(0),Q(1),Q(1),Q(0)]
    def scalar(A):
        x,y,z=take(A)
        return (x-z)/2-e*(y-r*(x+z)/2)
    M=2+5*r+4*r**2-r**3-2*r**4-r**5
    L=r**4+8*r**3+25*r**2+34*r+17
    U=r**8+10*r**7+42*r**6+100*r**5+157*r**4+183*r**3+164*r**2+96*r+24
    V=6*r**5+30*r**4+57*r**3+54*r**2+28*r+7
    D=r*r*e*e*U-V
    assert M>0 and U>0 and D
    h=-r*e*L*M/(2*D)
    def accel(m,j,T=Y):
        a=[Q(0) for i in X]
        for i,k in combinations(range(4),2):
            d=X[k]-X[i]
            t=(T[k]-T[i])**j/d**(j+2)
            a[i]+=m[k]*t
            a[k]-=m[i]*t
        return a
    # Force inverse by 2x2 blocks of the original equations.
    def masses(hh):
        A,B,C,F=(v/2+hh-t for t in X)
        R,S,T=u**(-2),v**(-2),r**(-2)
        p=1-R*R+S*T
        # m1=A-R*m2-S*m3, m0=T*m2+R*m3-B
        # C=-R*m0-T*m1+m3, F=-S*m0-R*m1-m2
        m3=(C-R*B+T*A)/p
        m2=(-F+S*B-R*A)/p
        return [T*m2+R*m3-B,A-R*m2-S*m3,m2,m3]
    m=masses(h)
    assert accel(m,0)==[v/2+h-t for t in X]
    assert scalar(accel(m,1))==0
    assert all(x==y for x,y in zip(m,masses(-h)[::-1]))
    assert scalar(accel(masses(-h),1))!=0
    assert take(accel(m,1,E))[1]-r*(take(accel(m,1,E))[0]+take(accel(m,1,E))[2])/2
    for i,c in [(2,v),(3,r)]:
        j=i if e>0 else 3-i
        assert (m[j]>0)==((c*abs(e)-1)/D>0)
    s=-scalar(accel(m,2))
    assert bool(s)==bool((r*r*e*e-1)*(v*v*e*e-1))
    assert det(take(X),take(Y),take(E))==-2
    return X,Y,m,s,D

def volumes(r, data, a, p, w, shift=0, axial=4):
    X,Y,m,s,D=data
    # Adjacent separations. Coordinates in frame (X,Y,sE) or its shear.
    x=(Q(1),r,Q(1))
    y=(Y[1]-shift,1-r*shift,-Y[1]-shift)
    z=(s,Q(0),-s)
    zero=(Q(0),)*3
    denom=det(x,y,z)
    q=[(x,zero,zero),(y,tuple(u+p*v for u,v in zip(y,x)),x)]
    # Binomial sum for each undirected segment; all lengths normalized at t=0.
    for n in range(1,7):
        net=[[Q(0) for j in range(3)] for i in range(4)]
        for i,j in combinations(range(4),2):
            d=X[j]-X[i]
            edge=[[sum(z[i:j]) for z in qr] for qr in q]
            g=[Q(0)] + [sum(
                b*edge[k][l]*edge[h-k][l]
                for l,b in enumerate((1,axial,w)) for k in range(h+1))/d**2 for h in range(1,n+1)]
            term=[Q(1)]+[Q(0)]*n
            inverse=term.copy()
            for k in range(1,n+1):
                term=[-Q(2*k+1,2*k)*sum(g[l]*term[b-l] for l in range(1,b-k+2))
                      if b>=k else Q(0) for b in range(n+1)]
                inverse=[u+v for u,v in zip(inverse,term)]
            for t in range(3):
                pull=sum(edge[n-k][t]*inverse[k] for k in range(n+1))/d**3
                net[i][t]+=m[j]*pull
                net[j][t]-=m[i]*pull
        h=Q(a)/(n*(n+1))
        q.append(tuple(tuple(h*(net[j+1][t]-net[j][t]+(1-n*(n-1)//2)*q[n][t][j]) for j in range(3)) for t in range(3)))
    return [sum(det(q[i][0],q[j][1],q[k][2])
           for i in range(n-1) for j in range(1,n-i) if (k:=n-i-j)>0)/denom/a for n in range(4,9)]

def eliminate(r,D,a,shift=0):
    J=volumes(r,D,a,0,0,shift)
    assert not J[0] and not J[1]
    pitch=-J[2]/2
    K=volumes(r,D,a,pitch,0,shift)
    assert not K[2]
    width=8*K[3]
    G=volumes(r,D,a,pitch,width,shift)
    assert not any(G[:4])
    return (width,G[4])
def recover(r,D):
    lo,hi,y,z=[eliminate(r,D,Q(a)) for a in (-1,1,-2,2)]
    b=(hi[0]-lo[0])/2
    c2=(hi[0]+lo[0])/2
    f2=((y[0]+z[0])/2-c2)/3
    c=c2-f2
    assert z[0]-y[0]==4*b
    f=((z[1]+y[1])-(hi[1]+lo[1]))/6
    k=((z[1]-y[1])-2*(hi[1]-lo[1]))/12
    d=(hi[1]+lo[1])/2-f
    j=(hi[1]-lo[1])/2-k
    def test(a):
        return c+a*(b+a*f2),d+a*(j+a*(f+a*k))
    return (c,b,f2,d,j,f,k),test

def main():
    count=pos=small=reject=bound=shifted=0
    for r in [Q(1,50),Q(1,10),Q(1,4),Q(299,700),Q(3,7),Q(301,700),Q(1,2),Q(1),Q(4,3),Q(10,7)]:
        if 2+5*r+4*r**2-r**3-2*r**4-r**5<=0:
            continue
        for sign in (-1,1):
            for x in [Q(1,17),Q(5,11),Q(999,1000)]:
                for large in [False,True]:
                    e=sign/(x*r) if large else sign*x/(r+2)
                    D=geometry(r,e)
                    count+=1
                    pos+=int(all(m>0 for m in D[2]))
                    assert (D[-1]>0)==large
                    (c,b,f2,d,j,f,k),test=recover(r,D)
                    wide=Q(1)/(6*r)
                    assert c<0
                    if large or r>=Q(3,7):
                        assert 4*f2*c>b*b
                    else:
                        small+=1
                        assert b<0 and c-b*wide<0
                        assert test(-wide)[0]<0 and test(wide)[0]<0
                        assert d<0 and j<0 and f<0
                        assert test(wide)[1]>0
                    for a in [wide,-wide,wide/3,-wide*7]:
                        # Additional tests in the shifted frame with first edge zero.
                        assert test(a)==eliminate(r,D,a,e)
                        shifted+=1
                        if test(a)[0]>=0:
                            assert test(a)[1]*a>0
                        if r==Q(3,7):
                            bound+=1
                    v=volumes(r,D,Q(1),0,0,0,3)
                    assert v[0] or v[1]
                    reject+=1
    print("PASS",count,"reconstructions,",pos,"positive masses,",small,"short small-gap cases,",shifted,
          "shifted predictions incl",bound,"at 3/7,",reject,"incorrect shears rejected.")
if __name__=='__main__':
    main()

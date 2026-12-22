"""Test the second quadratic lock using particle accelerations on the signed conic.

The calculation uses modular interpolation of a rational function of w=z+R.
It differentiates the actual force kernel in the normal direction before the
angular projection. It never uses a kinetic dual to compute the left side.
"""
from itertools import product
from math import comb


def inv(x):
    return pow(x, -1, P)


def divide(x, y):
    return x*inv(y) % P


def dot(x,y):
    return sum(i*j for i,j in zip(x,y)) % P


def component(m,g,d,arr):
    """Build the absolute kicks before differencing them."""
    z=[0]*3
    for i,j,r,val in zip((0,1,0),(1,2,2),(d,d,2),arr):
        delta=divide(g*val,r**3)
        z[i]-=m[j]*delta
        z[j]+=m[i]*delta
    return [(z[j]-z[i])%P for i,j in ((0,1),(1,2),(0,2))]


def response(w,h,d,a,b,g,e,f):
    z=divide(w-inv(w),2)
    r=divide(w+inv(w),2)
    normal=[e+f,e-f,2*e]
    v=[(1,h),(1,-h),(2,0)]
    H=[(-h,1),(-h,-1),(0,0)]
    t=[z,z,z-h]
    radii=[r,r,z-h]
    m=[a,b,a]
    A=[inv(y*(y+c)) for y,c in zip(radii,t)]
    pos=[((x*c+u)%P,(y*c+r0)%P) for (x,y),(u,r0),c in zip(v,H,t)]
    for x,j,y in zip(pos,v,radii):
        assert (dot(x,x)-y*y*dot(j,j))%P==0
    I=[[(divide(j,y)+F*b0)%P for j,b0 in zip(V,B)] for V,B,y,F in zip(v,H,radii,A)]
    U=list(zip(*(component(m,g,d,axis) for axis in zip(*I))))
    dU=component(m,g,d,[y*l%P for y,l in zip(A,normal)])
    col=[]
    for i in range(3):
        dt=divide(dot(v[i],U[i]),dot(v[i],v[i]))
        dr=divide(dot(pos[i],U[i]),dot(v[i],v[i])*radii[i])
        dA=-A[i]**2*((2*radii[i]+t[i])*dr+radii[i]*dt)
        col.append((dA*normal[i]+A[i]*dU[i])%P)
    D=component(m,g,d,col)
    M=2*a
    N=divide(2*a*b,2*a+b)
    # L(Y)=ell dot (dB cross H + B cross dH) in the principal axes.
    value=-N*h*h*f*divide(D[0]+D[1],2)+M*e*divide(D[0]-D[1],2)
    return value % P


def prod(A,B,n=20):
    out=[0]*min(n,len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B):
            if i+j>=n:break
            out[i+j]+=x*y
    return [c%P for c in out]


def ev(A,x):
    y=0
    for j in reversed(A):y=(x*y+j)%P
    return y


def interpolate(xs,ys):
    polynomial=[0]*len(xs)
    power=[1]
    for x,y in zip(xs,ys):
        c=divide(y-ev(polynomial,x),ev(power,x))
        for i,b in enumerate(power):
            polynomial[i]=(polynomial[i]+c*b)%P
        power=prod(power,[-x,1])
    return polynomial


def shifted(A,x,n):
    return [sum(comb(j,i)*c*pow(x,j-i,P) for j,c in enumerate(A) if j>=i)%P for i in range(n)]


def ratio(A,B,n):
    q=[]
    for j in range(n):
        q.append(divide(A[j]-sum(B[j-k]*q[k] for k in range(j)),B[0]))
    return q


def test(u,v,length,a,b,g,e,f):
    h,d=divide(v,u),divide(length,u)
    assert d*d%P==(1+h*h)%P and (d*d-4)%P
    # Poles in w are limited to R=0 and T3=0 and have order at most four.
    den=[1]
    for j in range(4):
        den=prod(prod(den,[1,0,1]),[-1,-2*h,1])
    xs=[i for i in range(1,35) if ev(den,i)][:22]
    ys=[ev(den,x)*response(x,h,d,a,b,g,e,f)%P for x in xs]
    num=interpolate(xs[:17],ys[:17])
    assert all(ev(num,x)==y for x,y in zip(xs,ys))
    # w=0 has z=-1/(2w)+O(w). The branch point w=i has ramification index two.
    minus=divide(-ratio(num,den,2)[1],2)
    num1=prod(num,[1,0,1])
    den1=prod(den,[0,0,2])
    factor=shifted(den1,I,8)
    assert not any(factor[:4]) and factor[4]
    finite=divide(ratio(shifted(num1,I,4),factor[4:],4)[3],2)
    tau=divide(b,2*a+b)
    y1=(tau*h*h*f-divide(e,tau))%P
    y2=(tau*h*h*f+divide(e,tau))%P
    S=((e+f)*y1+(e-f)*y2)%P
    T=((e+f)*y2+(e-f)*y1)%P
    assert (S+T-4*tau*h*h*e*f)%P==0
    c=a*a*b*g*g
    predicted=(-8*h*c*inv(d**5)*(inv(d**3)+inv(8))*S)%P
    assert minus==predicted,(P,u,v,a,b,g,e,f,minus,predicted)
    if not S:
        assert finite==divide(I*c*T,2*d**6),(P,u,v,a,b,g,e,f,finite,T)
    if minus:
        for alt in (-predicted,2*predicted,-8*h*c*inv(d**5)*(inv(d**3)-inv(8))*S):
            assert minus != alt%P
    elif finite:
        assert not S
        for alt in (-finite,2*finite,divide(I*c*S,2*d**6)):
            assert finite != alt%P
    if not e*f:
        assert not any(num)
    assert bool(minus or finite)==bool(e*f)
    return (bool(minus),not S and bool(finite),not e*f)


if __name__=="__main__":
    counts=[0,0,0]
    for P in (1009,1213,2017):
        I=next(j for j in range(1,P) if (j*j+1)%P==0)
        for (u,v,hyp),g,(e,f) in product(((3,4,5),(4,3,5),(5,12,13),(8,15,17)),
                  (1,3),((1,0),(0,1),(2,-1),(1,1),(1,-1),(-3,2))):
            masses=[(1,2),(2,3),(3,7)]
            if v>u:masses.append((v-u,2*u))
            for a,b in masses:
                result=test(u,v,hyp,a,b,g,e,f)
                for j,t in enumerate(result):counts[j]+=t
    print(f"PASS {sum(counts)} normal tests, {counts[0]} by infinity, {counts[1]} only by ramified finite residue, {counts[2]} symmetric cancellations, {3*(counts[0]+counts[1])} altered predictions excluded.")

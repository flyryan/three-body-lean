"""Explore eliminants of equations from series.py by exact polynomial arithmetic."""
from series import *
base=C.gens()

def sub(F,i,h,w):
    # replace generator i by h/w, multiplying through by w^degree.
    x=base[i]; n=F.degrees()[i]
    if n<=0:return F
    pieces=[zero]*(n+1)
    for a,c in F.to_dict().items():
        e=a[i]
        z=list(a);z[i]=0
        pieces[e]+=C.from_dict({tuple(z):c})
    s=pieces[n]
    for j in range(n-1,-1,-1):
        s=s*h+pieces[j]*w**(n-j)
    return s

def clean(F,W):
    g=F.gcd(W)
    while g.degrees()!=(0,)*6:
        F=F/g
        g=F.gcd(W)
    return F/F.leading_coefficient() if F else F


def monic(F):
    if not F:
        raise ArithmeticError("zero normalized")
    return F/F.leading_coefficient()

def prove(label,F,G):
    if F!=G:
        raise ArithmeticError(label+" failed")
    print("OK",label,flush=True)

def factors(label,F,G):
    prove(label,monic(F),monic(G))

P=(t-2)*(85*t-33)*r-137*t+189
gap=r*(r-1)*(22*r+63)*(63*r+22)
J=4025*t**3*r-6466*t**2*r+4691*t**2-6237*t*r-19728*t+6138*r+17577
def start():
    rows=expand(3)
    prove("fourth",12*rows[4],-7*b*m*P)
    prove("fifth",1728*rows[5],m*(3*(4*b*b-1)*J-P*(252*p+36029*m*b*(r+1))))
    prove("separate P and J",P.resultant(J,0),9150040800*gap)
    rows=expand(4,exceptional=True)
    prove("vertical fourth",12*rows[4],-595*b*m*r)
    prove("vertical fifth",576*rows[5].subs({4:0}),-35*r*m*(204*p+115))
    prove("vertical sixth",1728*rows[6].subs({4:0,1:fmpq(-115,204)}),-7*r*m*m*(1878*r+30235))

def step(A,i,k):
    h=-A[k].subs({i:0})
    w=A[k].derivative(i)
    prove("V%d linear in %s"%(k,base[i]),A[k],w*base[i]-h)
    # When the pivot w is nonzero this preserves every common zero.
    # Verify nonvanishing separately by factors or resultant gcd.
    for j in A:
        if j>=k:
            e=sub(A[j],i,h,w)
            if j==k and e:
                raise ArithmeticError("incorrect pivot")
            A[j]=clean(e,w) if e else zero
    return h,w

def skew(sign):
    print("shear",sign,"/ 2")
    A={n:j/m for n,j in expand(8,B=sign*one/2).items() if n>=4}
    h,rD=step(A,5,4)
    R=(t-2)*(85*t-33)
    factors("r pivot",rD,R)
    factors("r numerator",h,137*t-189)
    prove("r pivot nonzero",(137*t-189).resultant(R,0),-981240*one)
    prove("eliminate shear",A[5],zero)
    v,pD=step(A,1,6)
    factors("p pivot",pD,t*(t-1)*(2*t-3)*R)
    for point,impossible in [(0,22*r+63),(1,r-1),(fmpq(3,2),63*r+22)]:
        factors("p pivot excludes "+str(point),P.subs({0:point}),impossible)
    zN,zD=step(A,2,7)
    factors("z pivot",zD,R**2)
    factors("joint last two",(A[8].resultant(A[9],3)).gcd(A[8].resultant(A[10],3)),R**12)
    return A

def straight():
    print("shear zero")
    A={n:j/(m if n%2 else m*m) for n,j in expand(8,B=zero).items() if n>=5}
    for k in A:
        a=A[k].to_dict()
        if not all(i[3]%2==0 for i in a):
            raise ArithmeticError("unexpected parity")
        A[k]=C.from_dict({i[:3]+(i[3]//2,)+i[4:]:y for i,y in a.items()})
    h,D=step(A,1,5)
    factors("p pivot",D,P)
    factors("p numerator",h,J)
    g=A[6]
    M,MD=step(A,3,7)
    Z,ZD=step(A,2,8)
    for u,v,B,name in [(M,MD,gap**3,"M pivot"),(Z,ZD,(r+1)*gap**4,"Z pivot"),
                       (A[9],A[10],(r+1)*gap**8,"last two")]:
        factors(name,g.resultant(u,0).gcd(g.resultant(v,0)),B)
    return A

if __name__=="__main__":
    start()
    for sign in [-1,1]:
        skew(sign)
    straight()
    print("PASS no common zero through V10 in the stated chart when m≠0, r>0 and r≠1")

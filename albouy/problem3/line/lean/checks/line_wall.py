"""Direct rational tests of the two binary charts and the conditional mass reduction."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from line_balance import first,turn


def shape(a,b,c,w,U,V,d,e,f):
    t=a+b+c
    D=(2-3*w/2)*(a+c)
    W=a*a*b+2*a*a*c+5*a*b*b+a*b*c+2*a*c*c+5*b*b*c+b*c*c
    X=(b+c)*(U-D)-c*(V+D-2*c)
    Y=(a+b)*V-a*(U-2*a)
    Z=(a+c)*(-4*(a+b)+U-2*(b+c)+4*b)+c*(2*(a-c)-U+V+2*c)-3*w*(5*b*(a+c)+c*c)/2
    assert 2*(b*Z-a*X-c*Y)==4*t*(a*c-b*(a+c))-3*w*W
    l=(b+c)*e-2*c*d-16*(b+c)**2*t
    j=(a+b)*e-2*a*f-16*(a+b)**2*t
    k=(a+c)*(e-2*f)+2*c*(d-e+f)-16*(a+c)*(a-c)*t
    assert l-j+k==32*b*(a-c)*t
    p=e-4*d/3-60
    g=f-4*d/9-Q(100,3)
    q=e-4*f/3-60
    m=f-(d-e+f)/4-30
    assert p/112-3*g/70-9*q/560+m/35==1
    return X,Y,Z


def sheet(a,c,z,shift):
    b=a*c/(a+c)
    s=z-shift
    u=1+(1-2*shift)*z
    g=turn(a,b,c,s)
    dp=a+b+c*(1/s**2-1/(s+1)**2)+2*(b+c)/s**3+2*(a+c)/(s+1)**3
    M=2*(a+b)*s*s+4*(a+c)*s+2*(a+c)+2*(b+c)/s+2*(a+c)/(1+s)
    if shift==0:
        p=[-b-c,-2*b-3*c,-b-3*c,3*a+b,3*a+2*b,a+b]
        q=[4*(b+c),12*b+13*c,12*b+15*c,7*a+7*b+10*c,9*(a+b),9*(a+b),3*(a+b)]
        m=[2*(b+c),4*(a+c)+2*(b+c),6*(a+c),2*(a+b)+4*(a+c),2*(a+b)]
    else:
        p=[-a-c,2*a+3*c,-a-2*b-3*c,a+3*b,-2*a-3*b,a+b]
        q=[4*(a+c),-12*a-13*c,12*a+15*c,-a-b-10*c,-9*(a+b),9*(a+b),-3*(a+b)]
        m=[2*(a+c),-2*(a+3*c),6*(c-b),2*(a+3*b-2*c),-2*(a+b)]
    def at(v):return sum(r*z**i for i,r in enumerate(v))
    assert at(p)==u*u*z*z*g and at(q)==u**3*z**3*(2*dp-first(a,b,c,s))
    assert at(m)==u*z*M
    assert shape(a,b,c,Q(0),4*(a+c),2*(a+c),z,1/z,z*z)==(0,0,0)
    if a==c==1:
        if shift==0:
            assert 2*at(p)==(z-1)*(3*z**4+11*z**3+18*z**2+11*z+3)
            assert 2*at(q)==9*z**6+27*z**5+27*z**4+41*z**3+42*z**2+38*z+12
            assert at(m)==(z*z+3*z+1)*(3*z*z+2*z+3)
        else:
            assert 2*at(p)==(z-2)*(3*z**4-z**3+3*z**2-4*z+2)
            assert 2*at(q)==-9*z**6+27*z**5-27*z**4-23*z**3+54*z**2-50*z+16
            assert at(m)==(1-z-z*z)*(3*z*z-4*z+4)


if __name__=='__main__':
    n=k=s=0
    A=[Q(i) for i in range(1,7)]
    for a,b,c,w in product(A,A,A,[Q(0),Q(1,7),Q(1,2),Q(1)]):
        shape(a,b,c,w,b-c,a-2*c,w+b,c*w,Q(a,2))
        n+=1
    for a,c,z,j in product(A,A,[Q(-3),Q(-2,3),Q(1,7),Q(3,2),Q(3)],(0,1)):
        sheet(a,c,z,j)
        k+=1
    for a,r in product(A,[Q(i,40) for i in range(1,20)]):
        b=a*r
        v=(a-2*b)*(b+2*a)
        w1=4*v/(3*(10*b*b+3*a*b+4*a*a))
        w2=v/(3*(3*b*b+6*a*b+2*a*a))
        assert w1>w2>0
        s+=1
    print("PASS",n,"eliminations,",k,"chart identities and",s,"symmetric conflicts.")

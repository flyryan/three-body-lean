"""Separate verification of the two shifted combinations over F_31 and ratio specialization.
Input tables are read directly. The Cartesian force recursion in half_chart predates this extension.
"""
import half_chart as n
from ast import literal_eval as lit
from itertools import product
from fractions import Fraction as F
from pathlib import Path
import re
p=n.p=31
I=n.I
n.X=X=(0,2,4,6)
def read(name,key):
    text=(Path(__file__).resolve().parents[1]/'LineEven'/name).read_text()
    return lit(re.search(r'def '+key+r' [^\n]*:= (\[.*?\])\n\n',text,re.S)[1])
polys=[read('Tables.lean','p'+str(i)) for i in (8,9,10)]
witness=read('Corners.lean','columns')
assert [k for k,b in witness]==[0,192]
def ev(P,x,y,z=1,d=0):
    return sum(c*x**(k%16)*y**(k//16)*z**(d-k//16) for k,c in P)%p
def values(x,y,z=1):
    return tuple(ev(P,x,y,z,d) for d,P in enumerate(polys,3))
def check_grid():
    changed=total=0
    for j,W in witness:
        a=[0]*208
        for d,(P,b) in enumerate(zip(polys,W),3):
            assert all(k%16<=2*d and k//16<=d for k,_ in P)
            for k in range(208):
                if k%16>15-2*d or k//16>12-d:continue
                b,h=divmod(b,32)
                for i,c in P:
                    assert k%16+i%16<16
                    a[k+i]=(a[k+i]+h*c)%p
                total+=1
            assert not b
        assert a==[int(k==j) for k in range(208)]
        for P in polys:
            for k,c in P:
                assert c%p
                v=a.copy()
                v[k]=(v[k]+c)%p
                assert v!=a
                changed+=1
    assert total==440
    for t in range(p):
        assert all(any(values(t,y)) for y in range(p))
        assert any(values(t,1,0))
    print('PASS two combinations,',total,'multipliers,',changed,'coefficient changes, 992 charts including 31 infinite scales')
def particles():
    # Solve the four constant and linear acceleration equations directly.
    A=[[0 if i==j else (1 if i<j else -1)*n.inv((X[j]-X[i])**2)%p for j in I] for i in I]
    f,pv=n.solve([r+[1,-X[i]] for i,r in enumerate(A)])
    assert pv==[0,1,2,3]
    B,C=zip(*[r[4:] for r in f])
    assert B==(4,22,9,27) and C==(15,28,5,8)
    vcount=controls=on=0
    for t in range(p):
        T=[0,0,1,t]
        def test(M,d):
            a=[sum(A[i][j]*M[j]*pow((T[j]-T[i])*n.inv(X[j]-X[i]),d,p) for j in I if i!=j)%p for i in I]
            return n.det(X,T,a)*n.inv(2)%p
        l,h=test(B,1),-test(C,1)
        assert l==(30+4*t+8*t*t)%p and h%p==-(27+18*t+15*t*t)%p
        N=[(h*x+l*y)%p for x,y in zip(B,C)]
        assert not test(N,1)
        D=t*(t-17)*(t-2)%p
        if D==0:
            assert 0 in N and all(not test(N,d) for d in range(1,12))
            continue
        c=-test(N,2)*n.inv(D)%p
        if not c:
            assert t==1 and N==N[::-1]
            continue
        # The even and odd directions give paired weights. Only the odd one had c=0.
        assert t!=1 and (N==N[::-1])==(t==3)
        if t==3:assert N==[9,21,21,9] and c==1
        for a in [1,2,3,4,5,6,7,30]:
            def vol(P,W,d):
                return n.flight([a*u%p for u in N],l*a,T,P,W,d)
            P=n.scalar_pair(vol(0,0,6)[6],vol(1,0,6)[6])
            W=n.scalar_pair(vol(P,0,7)[7],vol(P,1,7)[7])
            z=vol(P,W,10)
            assert not any(z[:8])
            assert vol(P+1,W,6)[6] and vol(P,W+1,7)[7]
            b=tuple(s*n.inv(2*a*c*D)%p for s in z[8:])
            assert b==values(t,a),(t,a,b,values(t,a))
            on+=3*int(5<=t<=15 and a<=6)
            vcount+=3;controls+=2
            controls+=sum(2*int(k!=0 and k!=2*k%p and k!=-k%p) for k in b)
    assert on==198
    print('PASS',vcount,'Cartesian comparisons incl',on,'formal grid,',controls,'pitch, scale, sign or factor changes detected')
def order():
    c=neg=0
    for i,j in product(range(17),repeat=2):
        a,b=1+2077*j,1+2077*i
        r=F(b,a)
        u=2+2*r;v=u+2
        assert F(u,2)==1+r and v/2==2+r
        for p0 in (31,67):
            def mod(s):
                return s.numerator*pow(s.denominator,-1,p0)%p0
            assert (mod(v/2),mod(v),mod(u))==(3,6,4)
            assert mod(u)!=3 and mod(2+r+1)!=3
            c+=1;neg+=2
    for u in [F(3),F(4),F(17,6),F(477,7)]:
        for d,t,x in product(range(-4,5),repeat=3):
            def reverse(d,t,x):
                return ((u-2)*t-u*d)/2,(u*t-(u+2)*d)/2,-x+F(d-t,2)
            def col(d,t,x):
                return [0,2*x,u*x+d,(u+2)*x+t]
            w=col(d,t,x)
            assert col(*reverse(d,t,x))==[y-w[-1] for y in reversed(w)]
            assert reverse(*reverse(d,t,x))==(d,t,x)
    print('PASS',c,'specializations and',neg,'incorrect charts exposed, 2916 exact reversal tests')
if __name__=='__main__':
    check_grid()
    particles()
    order()

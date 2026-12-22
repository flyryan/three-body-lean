"""Additional equations retaining singular scale fibres."""
from derive import val,emit,Z,fmpq
from norms2 import Zpoly,dump
import time,sys
Q=fmpq
H,B,D=val(7,1,0),val(7,0,0),val(8,0,1)
a,b=val(8,0,0),val(8,1,0)
V=a*H-b*B
C=val(10,0,2)
lam=-480*(-Q(299,7168)+Q(41,1344)*Q(35,24))
rho=20*Q(41,1344)+lam*Q(11,14)
assert not C-D*lam-val(6,0,0)*rho
print('coefficient',lam,rho,flush=True)
J=[val(9,i,0) for i in range(3)]
K=[val(10,i,0) for i in range(3)]
j=[val(9,i,1) for i in range(2)]
k=[val(10,i,1)-x*lam for i,x in enumerate([a,b])]
def part(x):
    return x[0]*H**2-x[1]*H*B+x[2]*B**2
def lead(x):
    return x[0]*H-x[1]*B
def q(x,y):
    return [D*x[0]-a*y[0],D*x[1]-a*y[1]-b*y[0],D*x[2]-b*y[1]]
def resultant(x,y):
    def m(i,j):return x[i]*y[j]-x[j]*y[i]
    return m(0,2)**2-m(0,1)*m(1,2)
def go(key):
    if key=='linear':f=D*part(K)-V*lead(k)
    if key=='rigid':f=lead(k)*part(J)-lead(j)*part(K)
    if key=='critical':f=resultant(q(J,j),q(K,k))
    emit(key,f)
    g=Zpoly('G').resultant(Zpoly(key),2)
    dump(key,g,'factor' if key=='linear' else 'fast')
for name in sys.argv[1:]:go(name)

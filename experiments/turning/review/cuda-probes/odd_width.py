"""Odd transverse direction on the central mass pencil. Exact evaluation."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'mirror-site-probes'))
import positive
from positive import Q,r,one,q,X,masses,e0,r0,unit,R
h=Q(e0)
positive.e=q
T=(q,q,one,one)
m=masses(X[3]/2+h,1)
from positive import moment
U,V,P=moment(m,T)
K=moment(m,T,i=2)[2]
pitch=-K/(2*P)
Y=[a+pitch*b for a,b in zip(T,X)]
Z=[(U-pitch)*x+V*y+P*z for x,y,z in zip(X,T,positive.E)]
def table(i,j):
    a,b,c=moment(m,Y,Z,i,j)
    z=c/P
    y=b-z*V
    return a-z*(U-pitch)-y*pitch,y,z
data={'r':q,'w':q}
for i,j in [(2,0),(1,1),(0,1),(0,2),(3,0),(3,1),(4,0)]:
    for letter,z in zip('XYZ',table(i,j)):
        data[letter+str(i)+str(j)]=z
from flint import fmpq
src=json.loads(Path(__file__).with_name('rows.json').read_text())
def value(n,rpow=0,wpow=0):
    s=q
    for a,b,vs in src[str(n)]:
        if vs.count('r')!=rpow or vs.count('w')!=wpow:continue
        v=one*a/b
        for term in vs:
            if term not in ('r','w'):v=v*data[term]
        s=s+v
    return s
V6=value(6)
J,H,L,F,C=value(7),value(7,1),value(8),value(8,1),value(8,0,1)
assert not (C-(-data['Y20']/480-value(6)*fmpq(11,14)))
tau=-J/H
W=(L+F*tau)*480/data['Y20']
def info():
    for name,v in [('pitch',pitch),('A',data['Y20']),('H',H),('tau',tau),('width',W),('G',V6)]:
        print(name,v.dims(),v.value(1.051583,0.31),flush=True)
        for t in [v.n,v.d]:
            print([(k.degrees(),a,k.leading_coefficient()) for k,a in t.factor()[1]],flush=True)
if __name__=='__main__':info()

def cert():
    t=R.gens()[0]
    def image(poly,a=1,b=1,c=11,d=10,h2=0):
        z=q.n
        n=int(poly.degrees()[0])
        for (i,j),k in poly.to_dict().items():
            assert j in (0,2)
            z+=k*(h2 if j else 1)*(a+c*t)**int(i)*(b+d*t)**(n-int(i))
        return z
    def sign(name,z):
        a=list(z.to_dict().values())
        print(name,int(z.degrees()[0]),len(a),min(a)>0,max(a)<0,int(max(abs(x) for x in a)).bit_length())
        return 1 if min(a)>0 else -1 if max(a)<0 else 0
    assert sign('Gbelow', image(V6.n,0,1,1,1))*sign('Gabove',image(V6.n,11,10,1,0))==-1
    tol=sign('outer',image((m[0]/one).n.subs({1:fmpq(1,2)}),1,1,1,0))
    assert not m[0].n.subs({0:1,1:fmpq(1,2)})
    for name,X in [('Y20',data['Y20']),('H',H),('G',V6),('w',W)]:
        for i,z in enumerate([X.n,X.d]):
            if name=='G' and i==0:continue
            sign(name+str(i),image(z))
            if z.degrees()[1]:sign(name+str(i)+'b',image(z,h2=fmpq(1,4)))
if __name__=='__main__':cert()

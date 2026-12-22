from sympy import symbols,factor,together,Poly,intervals,sturm,cancel
r,h,e=symbols('r h e')
u=1+r
v=2+r
q=1/u**2
d=1/v**2
s=1/r**2
pf=1-q*q+d*s
X=(0,1,u,v)
m=((q-1-s)*h+1-u*q+v*s,(1-d+q)*h+d*u-v*q,(-q+d-1)*h-d+v,(s-q+1)*h+q-u)
m=[factor(z.subs(h,h+v/2)/pf) for z in m]
K=lambda W:(W[1]-W[0]+W[3]-W[2])/2
J=lambda W:W[2]-W[1]-r*K(W)
P=lambda W:(W[1]-W[0]-W[3]+W[2])/2-e*J(W)
Y=(0,e,1+e,1)
E=(0,1,1,0)
def row(i,j):
 return [sum((1 if k>l else -1)*m[k]*(Y[k]-Y[l])**i*(E[k]-E[l])**j/(X[k]-X[l])**(i+j+2) for k in range(4) if k!=l) for l in range(4)]
M,H=row(1,0),row(2,0)
a=factor(P(M));k=factor(P(H));b=factor(24*(P(row(0,1))-1)-94*J(M));n=factor(35*J(H)-24*(K(M)+P(row(1,1))))
F=factor(2*a*n+k*b)
A,B=F.as_numer_denom()

import json
from pathlib import Path
den=lambda x: list(map(int, Poly(x,r).all_coeffs()))
def expr(x):return [den(v) for v in factor(x).as_numer_denom()]
G={str(i)+str(j):den(c) for (i,j),c in Poly(A,e,h).terms()}
assert set(G)=={'01','10','12','21','30','32'} and Poly(B,h,e).total_degree()==0
Z={'G':G,'den':den(B),'m0':expr(m[0].subs(h,0)),'m1':expr(m[1].subs(h,0)),
   'b0':expr(m[0].diff(h)),'b1':expr(m[1].diff(h))}
for label,j in [('P',a),('K',k)]:
 m,n=j.as_numer_denom()
 Z[label]={str(i)+str(b):den(c) for (i,b),c in Poly(m,e,h).terms()}
 Z[label+'den']=den(n)
Path(__file__).with_name('sites.json').write_text(json.dumps(Z,sort_keys=True,separators=(',',':'))+'\n')
print({k:(len(v),max(map(abs,v))) for k,v in G.items()})

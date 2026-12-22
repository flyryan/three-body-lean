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
def fac(x):
 return factor(x.subs(e,0))
M,H=row(1,0),row(2,0)
a=fac(P(M));k=fac(P(H));b=fac(24*(P(row(0,1))-1)-94*J(M));n=fac(35*J(H)-24*(K(M)+P(row(1,1))))
F=factor(2*a*n+k*b)
print('P',a,'K',k,'Cp',b,'N',n,'G',F,sep='\n')
A,B=(F/h).as_numer_denom()
print(intervals(Poly(A,r),eps=1/100000))
for p in (67,1021):
 print(p,[(i,A.subs(r,i)%p) for i in range(1,p-2) if int(A.subs(r,i))%p==0 and B.subs(r,i)%p])

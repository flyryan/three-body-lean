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
a=Poly(A,e).nth(3)
outer=factor(-m[0].subs(h,0)/m[0].diff(h))
inner=factor(m[1].subs(h,0)/m[1].diff(h))
for f in (inner,outer):
 u0=factor(a.subs(h,f))
 print('bound',f)
 print(str(u0)[:150])
 print('roots',[(float(l),float(u)) for (l,u),n in intervals(Poly(u0.as_numer_denom()[0],r),eps=1/100000) if u>0 and l<2])
 for i in [0.01,0.1,0.3,0.5,0.8,1,1.2,1.432]:
  print(i,'hmax',float(f.subs(r,i)),'G_inf sign',float(u0.subs(r,i))>0)

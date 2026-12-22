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
print('denom',B)
for x,y in ((a,'P'),(k,'K'),(F,'G')):
 A0,B0=x.as_numer_denom()
 for t,coef in Poly(A0,e,h).terms():
    cf=factor(coef)
    print(y,t,cf,' +roots ',[(float(v),float(w)) for (v,w),_ in intervals(Poly(cf,r),eps=1/10000) if w>0 and v<1.433])
print('pair')
K=factor(A.subs(e,1/(r+2)))
print('K2',K)
print('K1',factor(A.subs(e,1/r)))
m0=m[0]
m1=m[1]
print('max h constraints',factor(-m0.subs(h,0)/m0.diff(h)),factor(m1.subs(h,0)/m1.diff(h)))

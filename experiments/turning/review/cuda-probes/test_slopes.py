import sympy as s
x,y,a,b,c,p,q=s.symbols('x y a b c p q')
z=x+y
A=c*(a*z+b*y);B=a*(c*z+b*x);t=(A*y+B*x)/z
S=[p,q,p+q];d=[x,y,z]
L=s.Matrix([[a+b,-c,c],[-a,b+c,a],[b,b,a+c]])
w=s.Matrix([[y,-x,0]])*L
C=[];D=[]
for i in range(3):
    j=(i+1)%3
    D.append(s.factor(w[i]*L[i,j]*d[j]-w[j]*L[j,i]*d[i]))
    C.append(w[i]*L[i,j]*(S[j]/2+S[i]*d[j]/d[i])+w[j]*L[j,i]*(S[i]/2+S[j]*d[i]/d[j]))
assert all(s.cancel(v+t*z)==0 for v in D)
C[1]=-C[1];C[2]=-C[2]  # shifts 2 to 3, 3 to 1 have opposite sign to 1 to 2
M=s.Matrix([[s.factor((C[i]-C[i-1]).diff(r)) for r in (p,q)] for i in range(2)])
N=s.Matrix([[-t*y/x,t-3*B],[3*A-t,t*x/y]])
print(M.applyfunc(s.factor))
print((M*N.inv()).applyfunc(s.factor))
print('det ratio',s.factor(M.det()/N.det()))

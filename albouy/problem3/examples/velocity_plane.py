"""Independent exact calculations for the planar velocity proof.

Run with python3 -B checks/velocity_plane.py and SymPy 1.14.0.
This does not participate in any Lean declaration.
"""
from sympy import (I, Poly, Rational, cancel, conjugate, diff, expand, factor,
                   symbols, sympify)


def zero(x):
    if cancel(x) != 0:
        raise AssertionError(factor(x))


# Compare the cubic residue and the post-Euler identity symbolically.
r,a,b,c,d,t,s,z,N,G,T,S,C,D,Z,L,M = symbols('r a b c d t s z N G T S C D Z L M')
# L=a+bz, M=b-az
x=L*c+b*t
y=M*d+a*s
u=L*t
v=M*s
chi=u*y-v*x
B=(y*u+x*v)/2
A=x*y
K=u*v
cp=c+t*r
dp=d+s*r
xp=x+u*r
yp=y+v*r
# W times t^2
W=xp*(N*(a*t+M*cp)*G+t*M*Z-cp*M*t*(T-r*C)-t*(2*a*s+M*dp)*(S-r*D)+2*yp*cp*D)
co=Poly(expand(W),r)
w=[co.nth(i) for i in range(4)]


assert co.degree() == 3
vals={L:a+b*z,M:b-a*z}
target=s*D*(a*L-b*M)+L*M*(N*G-t*T-s*S)
zero(((K*w[2]-3*B*w[3])/(K*t*t)-target).subs(C,-s*D/t).subs(vals))
sub={G:(t*T+s*S)/N,C:0,D:0}
zero((K*w[0]-B*w[1]-t*chi*(S*chi+t*(b*M*s*S-L*M*Z-a*L*t*T))/2).subs(sub).subs(vals))
print("Four cubic coefficients, residue, Euler identity and pole numerator passed")

# Compute the mixed meeting quadratic independently from two arbitrary edges.
e,f,X,R,Y,H=symbols("e f X R Y H")
xp=a*X+b*R
ym=e*Y+f*H
meet=(a+b*z)*(R-z*X)*ym-(f-e*z)*(Y+z*H)*xp
zero(Poly(meet,z).discriminant()+4*xp*ym*(e*R-f*X)*(a*H-b*Y))
# Failure control. In a forbidden orthogonal case the discriminant is a
# square up to a scalar, so the argument must actually use the dot products.
zero(Poly(meet.subs({a:1,b:2,e:-2,f:1}),z).discriminant()-
     (2*(X+2*R)*(H-2*Y))**2)
assert Poly(meet.subs({a:1,b:0,e:0,f:1}),z).degree() == 1
print("Mixed discriminant and orthogonal failure control passed")

# Compare Newton's field with the radial substitution on the generators.
l,fx,fr,B=symbols("lam fx fr speed")
R=t+z*c
Y=s-z*d
u=l*t
v=l*z*t
A=Y*u+d*v
L=R*u-c*v
om=fr-z*fx
nu=t*fx+c*om
def scaled(p):
    return (t**2*l**2*(t*diff(p,c)+s*diff(p,d))-B*c*diff(p,d)
            +c*t*om*diff(p,t)+t*(B-d*om)*diff(p,s)
            -t*om*diff(p,z)-nu*l*diff(p,l))
for lhs,rhs in [(c,L*u),(R,L*v),(Y,R*B-v*A),(d,u*A-c*B),
                (u,-L*fx),(v,-L*fr),(L,L*(c*fr-R*fx))]:
    zero(scaled(lhs)-rhs)
zero(2*c*om-nu-(c*fr-R*fx))
print("All transformed rates and determinant correction passed")

# Test real positions, velocities and physical parameters with exact arithmetic.
# The inverse mass matrix has rows (4,-2) and (-2,5).
# Relative edges are 3 and 4 at right angles. Angular momentum is zero.
m1,m2,m3=Rational(1,2),Rational(1,2),Rational(1,3)
edges=[(2,0),(-1,2),(1,2)]
kap=[m1*m2,m2*m3,m1*m3]
x=Rational(3,2)
r=Rational(3,4)+2*I
y,d=map(conjugate,(x,r))
length=[3,4,5]
xi=[a*x+b*r for a,b in edges]
eta=[a*y+b*d for a,b in edges]
for i in range(3):
    zero(xi[i]*eta[i]-length[i]**2)
forces=[k*u/R**3 for k,u,R in zip(kap,xi,length)]
fx,fr=[sum(e[j]*g for e,g in zip(edges,forces)) for j in (0,1)]
T=cancel(x*fr-r*fx)
assert T != 0
potential=sum(k/R for k,R in zip(kap,length))
zero(fx*y+fr*d-potential)
for u,v in [(sympify(1),sympify(0)),(x,r),(0,0)]:
    U,V=map(conjugate,(u,v))
    A=y*u+d*v
    B=u*U+v*V
    L=cancel(r*u-x*v)
    zero(x*U+r*V-A)
    zero(L*U-r*B+v*A)
    zero(L*V-u*A+x*B)
    zero((r*(-fx)+v*u-x*(-fr)-u*v)-T)
    assert (L == 0) == (v == r or u == 0)
print("Unequal-mass exact 3-4-5 test passed, including a radial instant and rest")
print("Torque on the determinant at both exceptional instants =", T)

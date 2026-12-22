"""Exact projective checks at the residual point, including vanishing scales.
Run with Python, python-flint 0.9.0, assertions enabled. For review only.
"""
from jets import expand,one,zero
import jets
from rational import X1,rows
from flint import nmod_mpoly_ctx
F=nmod_mpoly_ctx.get(['t','p','z','m','b','e'],67)
V=F.gens()
t,p,z,m,b,e=V
def reduce(f):
    return F.from_dict({k:int(c.p)*pow(int(c.q),-1,67)%67 for k,c in f.to_dict().items()})

def weights(f, degree):
    assert f
    for i,j,k,l,h,q in f.to_dict():
        assert i+h==0 and j+2*k+l+q==degree
    return f
def replace(f,**args):return f.compose(*[args.get(key,x) for key,x in zip("tpzmbe",V)])

def test():
    PP,JJ,GG,k,lev,inc=rows(*X1)
    P,J,G=map(reduce,[PP,JJ,GG])
    print('direction constraints',P,J,G)
    for poly, roots in [(P,[14,52]),(G,[10,38,56])]:
        v=poly.subs({0:1,5:0})
        assert v
        for y in roots:v*=t-y*e
        assert v==poly
    assert P.gcd(J).is_constant() and P.gcd(G).is_constant()
    for u in [14,52]:
        def row(n):
            f=replace(reduce(inc[n]),t=u*e)
            return weights(f/e**3,n-5)
        q6=row(6)
        pitch=-q6.subs({1:0})/q6.derivative(1)
        assert q6.derivative(1).is_constant() and not replace(q6,p=pitch)
        q7=replace(row(7),p=pitch)
        norm=-q7.subs({2:0})/q7.derivative(2)
        assert q7.derivative(2).is_constant() and not replace(q7,z=norm)
        a,c=[replace(row(n),p=pitch,z=norm) for n in [8,9]]
        assert a.gcd(c).is_constant() and weights(a,3) and weights(c,4)
        print('half',u,'pitch',pitch,'norm',norm,'obstructions',a,'and',c)
    for u in [10,38,56]:
        A=P.subs({0:u,5:1})
        C=J.subs({0:u,5:1})
        slope=-2*C/A
        assert slope.is_constant()
        def row(n):
            f=replace(reduce(lev[n]),t=u*e,p=slope*e)
            return weights(f/e**3,n-5-(n%2==0))
        f,g=row(7),row(8)
        def solve(F):
            return F.subs({3:1,5:0,2:0}), F.subs({3:0,2:1,5:0}), -F.subs({3:0,2:0})
        a,b,c=solve(f)
        r,s,l=solve(g)
        det=a*s-b*r
        assert det and det.is_constant()
        m2=(c*s-l*b)/det
        norm=(a*l-c*r)/det
        assert (replace(f,z=norm)%(m**2-m2)).is_zero()
        assert (replace(g,z=norm)%(m**2-m2)).is_zero()
        q=replace(row(9),z=norm)%(m**2-m2)
        assert (q/e**4).is_constant() and q
        print('flat',u,'pitch',slope,'scale square',m2,'norm',norm,'obstruction',q)
    print('PASS all three homogeneous directions on zero shear and both on half shear, including the points at infinity.')
if __name__=='__main__':
    assert __debug__
    test()

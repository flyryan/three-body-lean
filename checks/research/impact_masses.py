"""Exact formal Newton jets for contacts with different mass ratios.

Run python3 -B checks/research/impact_masses.py. Uses the existing independent
Newton recurrence in impact_jets.py. All arithmetic is rational or in
Q(sqrt(3),sqrt(10)) with one more positive square root for the transverse
velocity. The tests check coefficients and do not infer the
existence of a physical solution from a truncated power series.
"""
from dataclasses import dataclass
from fractions import Fraction as F
import impact_jets as ij

check = ij.check


@dataclass(frozen=True)
class Field:
    """Basis 1, sqrt(3), sqrt(10), sqrt(30). Rational values reduce to F."""
    a: F
    b: F
    c: F
    d: F

    @staticmethod
    def make(a, b, c, d):
        if b or c or d:
            return Field(a, b, c, d)
        return a

    def __add__(self, r):
        if isinstance(r,Ext):
            return NotImplemented
        if isinstance(r, Field):
            return Field.make(self.a+r.a, self.b+r.b, self.c+r.c, self.d+r.d)
        return Field(self.a+r, self.b, self.c, self.d)

    __radd__ = __add__

    def __neg__(self):
        return Field(-self.a, -self.b, -self.c, -self.d)

    def __sub__(self, r):
        return self+(-r)

    def __rsub__(self, r):
        return (-self)+r

    def __mul__(self, r):
        if isinstance(r,Ext):
            return NotImplemented
        a,b,c,d = self.a,self.b,self.c,self.d
        if isinstance(r, Field):
            e,f,g,h = r.a,r.b,r.c,r.d
            return Field.make(a*e+3*b*f+10*c*g+30*d*h, a*f+b*e+10*(d*g+c*h),
                              a*g+c*e+3*(d*f+b*h), a*h+d*e+b*g+c*f)
        return Field.make(a*r,b*r,c*r,d*r)

    __rmul__ = __mul__

    def __truediv__(self, r):
        return self*(F(1)/r)

    def __rtruediv__(self, r):
        a,b,c,d = self.a,self.b,self.c,self.d
        u = Field(a,-b,c,-d)
        v = Field(a,b,-c,-d)
        w = Field(a,-b,-c,d)
        cofactor = u*v*w
        norm = self*cofactor
        check(isinstance(norm,F) and norm, "field norm")
        return (r*cofactor)*(F(1)/norm)

    @staticmethod
    def pair_sign(a,b):
        # Sign of a+b*sqrt(3), using rational comparisons only.
        if a < 0:
            return -Field.pair_sign(-a,-b)
        if b >= 0:
            return int(bool(a or b))
        return 1 if a*a>3*b*b else -1

    def positive(self):
        # Sign of (a+b*sqrt(3))+(c+d*sqrt(3))*sqrt(10).
        a,b,c,d = self.a,self.b,self.c,self.d
        i,j = self.pair_sign(a,b),self.pair_sign(c,d)
        if i*j >= 0:
            return i+j > 0
        return i*self.pair_sign(a*a+3*b*b-10*(c*c+3*d*d), 2*a*b-20*c*d) > 0

    def __gt__(self,r):
        difference = self-r
        return difference.positive() if isinstance(difference,Field) else difference>0

    def __lt__(self,r):
        return (-self) > (-r)

    def __pow__(self,n):
        check(isinstance(n,int), "integer exponent")
        if n < 0:
            return (F(1)/self)**(-n)
        if n == 0:
            return F(1)
        if n == 1:
            return self
        k = self**(n//2)
        return (k*k)*self if n%2 else k*k


def exact(x):
    return isinstance(x,F) or (isinstance(x,Field) and
        all(isinstance(y,F) for y in (x.a,x.b,x.c,x.d)))


@dataclass(frozen=True)
class Ext:
    a: object
    b: object

    @staticmethod
    def make(a,b):
        return Ext(a,b) if b else a

    def __add__(self,r):
        if isinstance(r,Ext):
            return Ext.make(self.a+r.a, self.b+r.b)
        return Ext.make(self.a+r, self.b)

    __radd__ = __add__

    def __neg__(self):
        return Ext(-self.a,-self.b)

    def __sub__(self,r):
        return self+(-r)

    def __rsub__(self,r):
        return (-self)+r

    def __mul__(self,r):
        if isinstance(r,Ext):
            return Ext.make(self.a*r.a + self.b*r.b*band, self.a*r.b+self.b*r.a)
        return Ext.make(self.a*r,self.b*r)

    __rmul__ = __mul__

    def __truediv__(self,r):
        check(not isinstance(r,Ext), "extension denominator")
        return self*(F(1)/r)


z,o = F(0),F(1)
s3,s10 = Field(z,o,z,z),Field(z,z,o,z)
rad = s3*s10/6
d = (s3/3,)*3
x = (o,z,z)


# Formal extension by a real square root. Only the identity T^2=band
# matters. No division by elements outside the base field is needed.
band = F(105535,515088)-F(2525,96579)*(s3*s10)


transverse=Ext(z,o)

base_root = ij.root


def root(n):
    if n == F(5,6):
        return rad
    return base_root(n)


def fixture(q, imbalance, L, v, H, N=18):
    """Use reduced exterior mass one, outer length one, and kappa=2L^3/9."""
    a = (1+q)/q
    b,c = ((1+q)*(1+j*imbalance)/2 for j in (1,-1))
    mu = b*c/(b+c)
    check(a*(b+c)/(a+b+c)==1, "outer mass")
    G, bodies = ij.jacobi((a,b,c), L, d, x, v, H/mu, N)
    I = ij.physical((a,b,c),G,bodies)
    check(all(exact(y) for y in I), "field closure")
    reading = ij.read(I)
    check(reading == ij.predict((a,b,c),G,d,x,v,H/mu), "independent lower readings")
    B,Gamma = G*b*c,G*(a+b+c)
    check(2*B**3/(9*G*(b+c))==reading[2], "residue")
    alpha = L/B
    z,n,h = ij.dot(x,d),ij.dot(v,d),ij.dot(x,v)
    check(3*z**2==1, "angle")
    A2 = G*a*mu
    A3 = A2*imbalance
    A4 = A2*(b**3+c**3)/(b+c)**3
    A5 = A3*(b*b+c*c)/(b+c)**2
    Q = B**4 * A4 * (35*z**4-30*z**2+3)/8
    J = B**3 * A3 * ((15*z*z-3)*n/2-3*z*h)
    P = B**2 * A2 * (3*n*n-ij.dot(v,v)-Gamma*(3*z*z-1))
    bend = B**2 * A2 * F(27,7)*G*a*z*z*(1-z*z)
    fifth = B**5 * A5 * (63*z**5-70*z**3+15*z)/8
    end = (F(511,10)*P,F(101,2)*bend,98*fifth/reading[2])
    energy = H + ij.dot(v,v)/2 - Gamma
    return I, reading, (Gamma**2,energy,alpha), Q, J, end

def pair(D, v, delta, speed, velocity, H, order, N=18):
    check(D>1 and 0<v<1, "positive scaling")
    check((D*v)**2 == 1+(D**3-1)*(1-delta**2), "compatible octupoles")
    q = (D-1)/(1-v**3)
    p = (q+1)/D-1
    check(q>p>0 and 0<delta<1 and 0<delta/(D*v)<1, "different ratios")
    I,A,X,Q,J,T = fixture(q,delta,o,speed,H,N)
    K,B,Y,R,L,U = fixture(p,delta/(D*v),v,velocity,H,N)
    check(X==Y, "marker, total energy, scale")
    check(A==B, "match nine readings")
    alpha = X[-1]
    check(I[:order]==K[:order] and I[order]!=K[order], ("first difference",order))
    check(I[14]-K[14]==F(108,1001)*alpha**4*(Q-R), "fourteenth order")
    if order >= 15:
        check(I[15]-K[15]==F(2,21)*alpha**3*(J-L), "fifteenth order")
    if order >= 16:
        check(I[16]-K[16]==F(3,3640)*alpha**2*(sum(T)-sum(U)), "sixteenth order")
        check(T[1]!=U[1] and T[2]!=U[2], "bend and fifth power both differ")
        if speed[1]:
            check(T[0]!=U[0], "nonradial power differs")
        else:
            check(T[0]==U[0], "radial power agrees")
    return I,K,X,T,U


def check_tilted(H, coefficient):
    """Match Tilted.one and Tilted.two to the independent Cartesian recurrence.

    The recurrence sets the outer length to one and lets gravity vary.
    The two rescalings to the same prescribed gravity leave these data fixed.
    """
    h = (o-rad**3)/9
    g = F(2,9)+h
    L = (955-3888*h)/1456
    V = (8575+872640*h)/257544
    a = F(4486868204,2165485051)-F(67112581536,10827425255)*h
    gap = (42355815391762056783123401*h/153898351042415475618257587200
           + F(4179996561451858810547075851,12465766434435653525078864563200))
    check(2*band==V and H==5*L*a/9, "squared speed and inner energy")
    check(coefficient==gap and F(34263,10**8)<gap<F(34264,10**8), "gap in physical time")
    q = 2/(o-rad**3)
    for ratio, delta, k, strength, mix in [(q,s3/2,o,h,F(1,16)),
            ((q+1)/3-1,s3/(6*rad),rad,3*h,F(3,16))]:
        A = (1+ratio)/ratio
        B,C = ((1+ratio)*(1+j*delta)/2 for j in (1,-1))
        G = 2*k**3/(9*(B+C))
        check(G*A==strength and G*(A+B+C)==g, "strengths")
        check(k*k*B*C/(B+C)==L and k*k*B*C/(B+C)**2==mix, "pair factors")
        check(k*delta==3*d[0]*h/(2*strength), "signed mass imbalance")
    check(ij.dot(x,d)==s3/3 and ij.dot(d,(z,transverse,-transverse))==0,
          "common angle and zero projected velocity")
    print("PASS exact contact parameters and order-20 gap in Tilted.agreement and Tilted.delta20")


def main():
    check(s3*s3==3 and s10*s10==10 and rad*rad==F(5,6), "field basis")
    check(0<rad<1 and 0<s3/2<1 and (s3+s10)/(s3+s10)==1, "field arithmetic")
    check(band > 0 and transverse*transverse==band, "real transverse speed")
    ij.root = root
    try:
        tests = [(F(2),F(13,16),F(7,8),(o,z,z),(o,z,z),14),
                 (F(3),rad,s3/2,(z,4*o,2*o),(z,4*o,-2*o),15),
                 (F(3),rad,s3/2,(o,z,z),(o,z,z),16),
                 (F(3),rad,s3/2,(-o,o,-o),(-o,o,-o),16),
                 (F(3),rad,s3/2,(o,transverse,-transverse),(o,transverse,-transverse),18)]
        count = 0
        for H in [F(-7,3),z,F(17,9)]:
            for D,v,delta,u,w,order in tests:
                I,K,X,_,_ = pair(D,v,delta,u,w,H,order,N=20)
                if H==0:
                    print("order",order,"first signed difference",I[order]-K[order])
                count+=1
        # Choose equal nonradial velocities to cancel the degree-16 term,
        # then choose the common inner energy to cancel degree 18. All odd
        # powers agree here. Verify the exact signed discrepancy at 20.
        u = (z,transverse,-transverse)
        H = F(26641241887,77957461836)+s3*s10*F(5935335445,116936192754)
        I,K,meta,_,_ = pair(F(3),rad,s3/2,u,u,H,20,N=20)
        coefficient = (F(228059944998885866079759323,623288321721782676253943228160)
                       -s3*s10*F(42355815391762056783123401,9972613147548522820063091650560))
        check(coefficient>0 and I[20]-K[20]==coefficient, "twentieth order")
        check_tilted(H, coefficient)
        check(not any(I[1::2]+K[1::2]), "odd coefficients")
        check(meta[1]>0 and ij.cross(x,u)!=ij.ZERO, "positive energy and nonzero spin")
        print("order 20 first signed difference",I[20]-K[20])
        count+=1
        # These one-parameter changes preserve the first nine data. They
        # move the first discrepancy to three different earlier orders.
        nearby = ((u,H+F(1,1000000),18), ((o,transverse,-transverse),H,19),
                  ((z,transverse*F(101,100),-transverse*F(101,100)),H,16))
        for speed,h,first in nearby:
            pair(F(3),rad,s3/2,speed,speed,h,first,N=20)
            count+=1
        print("PASS",2*count,"exact spatial contact jets through 20 in a real extension",
              "with different mass ratios and first splits at 14, 15, 16, 18, 19, 20")
    finally:
        ij.root = base_root


if __name__ == "__main__":
    main()

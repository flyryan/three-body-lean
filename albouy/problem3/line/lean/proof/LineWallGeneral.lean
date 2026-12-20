import LineWallTest

/-! Local equations for an arbitrary positive harmonic triple. Letters a,b,c denote the scaled masses in body order. -/
namespace Three.LineWall
noncomputable section
open ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {n : ℕ}


def sideNumerator (a b c z : E) :=
  2*(-(b+c)-(2*b+3*c)*z-(b+3*c)*z^2+(3*a+b)*z^3+(3*a+2*b)*z^4+(a+b)*z^5)

def sidePotential (a b c z : E) :=
  2*(4*(b+c)+(12*b+13*c)*z+3*(4*b+5*c)*z^2+(7*a+7*b+10*c)*z^3+
    9*(a+b)*z^4+9*(a+b)*z^5+3*(a+b)*z^6)

def sideExpected (a b c z : E) :=
  (2*(b+c)+(4*(a+c)+2*(b+c))*z+6*(a+c)*z^2+(2*(a+b)+4*(a+c))*z^3+
    2*(a+b)*z^4)/(1+z)

def farNumerator (a b c z : E) :=
  2*(-(a+c)+(2*a+3*c)*z-(a+2*b+3*c)*z^2+(a+3*b)*z^3-(2*a+3*b)*z^4+(a+b)*z^5)

def farPotential (a b c z : E) :=
  2*(4*(a+c)-(12*a+13*c)*z+3*(4*a+5*c)*z^2-(a+b+10*c)*z^3-
    9*(a+b)*z^4+9*(a+b)*z^5-3*(a+b)*z^6)

def farExpected (a b c z : E) :=
  (2*(a+c)-2*(a+3*c)*z+6*(c-b)*z^2+2*(a+3*b-2*c)*z^3-2*(a+b)*z^4)/(1-z)

abbrev Near (P : LineValue.Point K E) (H : E → E) (z : E) (L : Fin (n+1) → E)
    (a b c d e f : K) :=
  Table P H z L (1+z) (sideNumerator (P.i a) (P.i b) (P.i c) z)
    (sidePotential (P.i a) (P.i b) (P.i c) z) (2*(P.i b+P.i c))
    (sideExpected (P.i a) (P.i b) (P.i c) z) d e f

abbrev Outer (P : LineValue.Point K E) (H : E → E) (z : E) (L : Fin (n+1) → E)
    (a b c d e f : K) :=
  Table P H z L (1-z) (farNumerator (P.i a) (P.i b) (P.i c) z)
    (farPotential (P.i a) (P.i b) (P.i c) z) (2*(P.i a+P.i c))
    (farExpected (P.i a) (P.i b) (P.i c) z) d e f

end
end Three.LineWall

import LineValueFinal

/-! A local test for the first and second moments at a binary direction. -/
namespace Three.LineWall
noncomputable section
open ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {n : ℕ}


/-- H = z d/dz, with a residue criterion applying to arbitrary meromorphic expressions. -/
structure At (P : LineValue.Point K E) (H : E → E) (z : E) : Prop extends Quiet P H where
  test : ∀ y : E, ∀ w : K, Value P (H y) w → w = 0
  vanish : Value P z 0
  nz : z≠0
  hz : H z=z
  constant : ∀ k : K, H (P.i k)=0

/-- Clearing 2 W⁴ in the equation, with p=2 W² z² P and q=2 W³ z³ (2P'−F). -/
def cleared (H : E → E) (W p q L : E) : Prop :=
  2*W^4*L*(H (H L) - 3*H L + 2*L) - W^2*p*(H L - L) - W*q*L + p^2=0

/-- The two moments in local coordinates. L is zB and mu is its mean. -/
structure Table (P : LineValue.Point K E) (H : E → E) (z : E) (L : Fin (n+1) → E)
    (W p q x mu : E) (d e f : K) : Prop where
  site : At P H z
  close : ∀ i, (L i - x)/z ∈ P.S
  rate : ∀ i, H (L i)/z ∈ P.S
  orbit : ∀ i, cleared H W p q (L i)
  mean : ∑ i, L i = ((n: E)+1)*mu
  variance : ∑ i, (L i-mu)^2 = ((n:E)+1)*z^2*(P.i d+P.i e*z+P.i f*z^2)

def sideP (z : E) := (z-1)*(3*z^4+11*z^3+18*z^2+11*z+3)
def sideQ (z : E) := 9*z^6+27*z^5+27*z^4+41*z^3+42*z^2+38*z+12
def sideMean (z : E) := (z^2+3*z+1)*(3*z^2+2*z+3)/(1+z)

def farP (z : E) := (z-2)*(3*z^4-z^3+3*z^2-4*z+2)
def farQ (z : E) := -9*z^6+27*z^5-27*z^4-23*z^3+54*z^2-50*z+16
def farMean (z : E) := (1-z-z^2)*(3*z^2-4*z+4)/(1-z)

/-- The same test applies at the left gap, by reversal, and at the right gap. -/
abbrev Side (P : LineValue.Point K E) (H : E → E) (z : E) (L : Fin (n+1) → E) (d e f : K) :=
  Table P H z L (1+z) (sideP z) (sideQ z) 3 (sideMean z) d e f

/-- At the zero of the sum of the signed gaps, use z=s+1. -/
abbrev Far (P : LineValue.Point K E) (H : E → E) (z : E) (L : Fin (n+1) → E) (d e f : K) :=
  Table P H z L (1-z) (farP z) (farQ z) 4 (farMean z) d e f

end
end Three.LineWall

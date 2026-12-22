import IsoFlexFinal

/-! Fractional base and height rates before choosing a signed altitude. -/
namespace Three.IsoPair
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {G m M : ℝ}
  {F W : E → E} {x d a b y : E}


def width (x d : E) := 4*d^2-x^2
def shape (m M : ℝ) := (2*m+M)/M
def ratio (m M : ℝ) := 4*M/m

def along (c : ℝ →+* E) (G m M : ℝ) (x d : E) :=
  -(2*c m*c G/x^3+c M*c G/d^3)
def across (c : ℝ →+* E) (G m M : ℝ) (d : E) :=
  -(2*c m+c M)*c G/d^3

/-- x is the full base length, d either equal distance. The logarithmic
rates refer to the base and double altitude, respectively. -/
structure Model (c : ℝ →+* E) (G m M : ℝ) (F : E → E) (x d a b : E) : Prop where
  law : Law F
  fixed : ∀ t,F (c t)=0
  gravity : 0<G
  twin : 0<m
  apex : 0<M
  nx : x≠0
  nd : d≠0
  nw : width x d≠0
  base : F x=a*x
  height : F (width x d)=2*b*width x d
  left : F a=along c G m M x d - a^2
  right : F b=across c G m M d - b^2

variable (s : Model c G m M F x d a b)
include s

omit [CharZero E] in
theorem shape_ne : c (shape m M) ≠ 0 := by
  apply (map_ne_zero_iff _ c.injective).mpr
  exact (div_pos (add_pos (mul_pos zero_lt_two s.twin) s.apex) s.apex).ne'

omit [CharZero E] in
theorem units : c (ratio m M)*(c (shape m M)-1)=8 := by
  have g : ratio m M*(shape m M-1)=8 := by
    unfold ratio shape
    field_simp [s.twin.ne',s.apex.ne']
    ring
  simpa only [map_mul,map_sub,map_one,map_ofNat] using congrArg c g

end
end Three.IsoPair

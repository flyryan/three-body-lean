import RatioShapeFinal

/-! Changing from the cosine derivative to the logarithmic shape derivative. -/
namespace Three.RatioScale
noncomputable section
open Polynomial RatioLocal RatioShape
variable {E : Type*} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r α β γ p q h t : E} {A B C U L M N P Q R V W δ η T a₀ c₀ δ₀ : E} {g : Clock D s}


def radial (F : E→E) (c a d A δ h W : E) :=
    (1+4*(1-c^2)*(F h+h^2)-4*c*h)*W^2
      +(2*(a+d)+6*c*A-4*(1-c^2)*F A)*W+δ^2+4*(1-c^2)*A^2=0

structure Change (g : Clock D s) (F : E→E) (η : E) : Prop where
  chain : ∀ x, D x=η*F x
  step : D η=2*η
  nz : η≠0

omit [CharZero E] in
lemma Change.cube (l : Change g F η) (x : E) :
    D (s^3*x)=3*(s^3*x)+s^3*η*F x := by
  rw [prodD g.law,powerD g.law,g.moves,l.chain x]
  norm_num
  ring

omit [CharZero E] in
lemma Change.hrate (l : Change g F η) (h : E) :
    D (η*h)=2*(η*h)+η^2*F h := by
  rw [prodD g.law,l.step,l.chain h]
  ring

omit [CharZero E] in
lemma Change.flow (l : Change g F η) (v : η*V=s^3*W)
    (w : F W=A+h*W) : D V=s^3*A+(1+η*h)*V := by
  have h':=congrArg D v
  rw [prodD g.law,l.step,l.cube,w] at h'
  apply mul_left_cancel₀ l.nz
  linear_combination h' - (3+η*h)*v

omit [CharZero E] in
lemma Change.twist (l : Change g F η) (z : s^3*δ≠0) (t : h*δ=C+F δ) :
    η*h=RatioShape.twist D η (s^3*C) (s^3*δ) := by
  rw [RatioShape.twist,l.cube,eq_div_iff z]
  linear_combination η*s^3*t

end
end Three.RatioScale

import RatioScaleFlow

/-! The unscaled radial and transport equations already give a contradiction. -/
namespace Three.RatioScale
noncomputable section
open Polynomial RatioLocal RatioShape
variable {E : Type*} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r α β γ p q h t : E} {A B C U L M N P Q R V W δ η T a₀ c₀ δ₀ : E} {g : Clock D s}


omit [CharZero E] in
lemma Change.quadratic (l : Change g F η) (v : η*V=s^3*W) (r : radial F c a d A δ h W) :
    equation D c η (s^3*a) (s^3*d) (s^3*A) (s^3*δ) (η*h) V := by
  have j : first D c η (η*h)=η^2*(1+4*(1-c^2)*(F h+h^2)-4*c*h) := by
    rw [first,l.hrate]
    ring
  have k : middle D c η (s^3*a) (s^3*d) (s^3*A)=
      η*s^3*(2*(a+d)+6*c*A-4*(1-c^2)*F A) := by
    rw [middle,l.cube]
    ring
  rw [equation,j,k,RatioShape.last]
  rw [show V=s^3*W/η by rw [eq_div_iff l.nz,mul_comm V,v]]
  have :=l.nz
  unfold radial at r
  field_simp
  linear_combination s^6*r

theorem Change.impossible (l : Change g F η)
    (z : Limits g c η (s^3*a) (s^3*d) (s^3*A) (s^3*C) (s^3*δ) c₀ a₀ δ₀)
    (t : h*δ=C+F δ) (w : F W=A+h*W) (r : radial F c a d A δ h W) : False := by
  have v : η*(s^3*W/η)=s^3*W:=by have :=l.nz;field_simp
  exact z.impossible (l.twist (z.split.ne z.split_ne) t) (l.flow v w) (l.quadratic v r)

end
end Three.RatioScale

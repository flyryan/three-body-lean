import RatioRadialForce

/-! The radial quadratic and the linear change of angular speed hold on the same solution. -/
namespace Three.RatioRadial
noncomputable section
open Polynomial RatioLocal RatioShape RatioScale
variable {E : Type*} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r α β γ p q h t : E} {A C W δ η a₀ c₀ δ₀ θ : E} {g : Clock D s}


omit [CharZero E] in
lemma Frame.quadratic (i : Frame F a b c d A C δ r w W z y)
    (n : δ≠0) (t : h*δ=C+F δ) (v : F w=w*θ) :
    radial F c a d A δ h W := by
  unfold radial
  linear_combination -i.forcing n t v + 4*(1-c^2)*i.direction n t v -
    4*c*W*i.factor n t + 2*W*i.split + 2*c*W*i.combine

theorem Frame.impossible (i : Frame F a b c d A C δ r w W z y)
    (l : Change g F η)
    (q : Limits g c η (s^3*a) (s^3*d) (s^3*A) (s^3*C) (s^3*δ) c₀ a₀ δ₀) : False := by
  have n:=right_ne_zero_of_mul (q.split.ne q.split_ne)
  have t : (C+F δ)/δ*δ=C+F δ := div_mul_cancel₀ _ n
  have v : F w=w*(F w/w) := by have :=i.speed;field_simp
  exact l.impossible q t (i.flow n t v) (i.quadratic n t v)

end
end Three.RatioRadial

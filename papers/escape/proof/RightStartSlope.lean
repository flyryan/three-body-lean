import RightStartData

/-! A nonzero torque coefficient and the leading slope and offset. -/
namespace Three.RightStart
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E}


variable [CharZero E] (u₀ : Feed H t a b e d B S n A y i o)
  (w₁ : Start G H t R B S n A y i o A₀ y₀ i₀ o₀)
include w₁

include u₀ in
lemma prepare : ∃ C f₁ q₁ u q, Parts H a d B S n A y i C f₁ q₁ u q := by
  apply parts
  · rw [u₀.gap]
    exact w₁.diagonal.value.ne one_ne_zero
  exact w₁.combined.value.ne (neg_ne_zero.mpr w₁.nz)

variable (v₀ : Parts H a d B S n A y i C f₁ q₁ u q)
  (w₂ : First B n A₀ y₀ i₀ f₀ q₀)
include v₀

omit [CharZero E] in
lemma torque : Near G R C (-B) := v₀.base.symm ▸ w₁.combined

include w₂

include u₀ in
lemma slope : Near G R f₁ f₀ := by
  have i : Near G R (a-d) 1 := u₀.gap.symm ▸ w₁.diagonal
  have j : Near G R 2 2 := by simpa using Near.nat G R 2
  apply quotient (j.mul i) (w₁.torque.add ((Near.const G R w₁.base).mul w₁.gap)).neg
    (by norm_num) v₀.first
  simpa only [mul_one] using w₂.slope

lemma offset : Near G R q₁ q₀ := by
  apply quotient (torque w₁ v₀) _ (neg_ne_zero.mpr w₁.nz) v₀.second w₂.drift
  have k : Near G R 2 2 := by simpa using Near.nat G R 2
  simpa only [add_zero] using
    (((Near.const G R w₁.rate).mul w₁.torque).add (w₁.torque.diff w₁.step)).sub (k.mul w₁.cross)

end
end Three.RightStart

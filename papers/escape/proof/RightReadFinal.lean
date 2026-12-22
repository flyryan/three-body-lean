import RightReadDrift

/-! After division by the leading power, both vertical defects have the same constant. -/
namespace Three.RightRead
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift RightStart 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E} {j₁ k₁ l₁ m₁ p₁ : E} {C₂ C₃ C₄ : SpaceRows.Row E}


variable [CharZero E] (u₀ : Feed H t a b e d B S n A y i o)
  (w₁ : Start G H t R B S n A y i o A₀ y₀ i₀ o₀)
include w₁

variable (v₀ : Parts H a d B S n A y i C f₁ q₁ u q)
  (w₂ : First B n A₀ y₀ i₀ f₀ q₀)
include v₀

variable (w₀ : Corrections H n y i f₁ q₁ u q A₁ C₁ D₁)
  (w₃ : Marks B n y₀ i₀ f₀ q₀ u₁ C₀ D₀)
include u₀ w₀ w₂ w₃

theorem corrections : Next G R A₁ (-q₁) (C₁-o) D₁ (o+i*(t^2*u)) (o+i*(t^2*u*q))
    u₁ (-q₀) (C₀-o₀) D₀ o₀ o₀ := by
  have ⟨j,k⟩ := coefs u₀ w₁ v₀ w₂
  exact ⟨leading u₀ w₁ v₀ w₂ w₀ w₃,(RightStart.offset w₁ v₀ w₂).neg,
    (weight u₀ w₁ v₀ w₂ w₀ w₃).sub w₁.low,last u₀ w₁ v₀ w₂ w₀ w₃,
    by simpa only [mul_zero,add_zero] using w₁.low.add (w₁.cross.mul j),
    by simpa only [mul_zero,add_zero] using w₁.low.add (w₁.cross.mul k)⟩

end
end Three.RightRead

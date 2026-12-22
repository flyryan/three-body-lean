import RightStartFinal

/-! Read the corrections with no division at a zero denominator. -/
namespace Three.RightRead
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift RightStart 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E} {j₁ k₁ l₁ m₁ p₁ : E} {C₂ C₃ C₄ : SpaceRows.Row E}


structure Marks (B n y₀ i₀ f₀ q₀ u₁ C₀ D₀ : E) : Prop where
  first : B/2*u₁= -(n*f₀)
  third : 2*(B/2)*C₀=2*i₀-y₀-2*f₀
  last : D₀=u₁-(n+2)*q₀

variable [CharZero E] (u₀ : Feed H t a b e d B S n A y i o)
  (w₁ : Start G H t R B S n A y i o A₀ y₀ i₀ o₀)
include w₁

variable (v₀ : Parts H a d B S n A y i C f₁ q₁ u q)
  (w₂ : First B n A₀ y₀ i₀ f₀ q₀)
include v₀

variable (w₀ : Corrections H n y i f₁ q₁ u q A₁ C₁ D₁)
  (w₃ : Marks B n y₀ i₀ f₀ q₀ u₁ C₀ D₀)
include u₀ w₀ w₂ w₃

lemma leading : Near G R A₁ u₁ := by
  have r:=RightStart.slope u₀ w₁ v₀ w₂
  have h:=((Near.const G R w₁.rate).mul r).add (r.diff w₁.step)
  rw [add_zero] at h
  exact quotient (RightStart.radial u₀ w₁ v₀ w₂) h.neg
    (div_ne_zero w₁.nz (by norm_num)) w₀.alpha w₃.first

lemma weight : Near G R C₁ C₀ := by
  have tw : Near G R 2 2:=by simpa using Near.nat G R 2
  have h:=((tw.mul w₁.cross).sub w₁.torque).sub (tw.mul (RightStart.slope u₀ w₁ v₀ w₂))
  exact quotient (tw.mul (RightStart.radial u₀ w₁ v₀ w₂)) h
    (mul_ne_zero (by norm_num) (div_ne_zero w₁.nz (by norm_num))) w₀.gamma w₃.third

lemma last : Near G R D₁ D₀ := by
  have tw : Near G R 2 2:=by simpa using Near.nat G R 2
  have p:=RightStart.offset w₁ v₀ w₂
  have h:=((leading u₀ w₁ v₀ w₂ w₀ w₃).mul (RightStart.drift w₁ v₀ w₂)).sub
    (((Near.const G R w₁.rate).add tw).mul p)
  rw [w₀.delta,w₃.last]
  simpa only [mul_one,sub_zero] using h.sub (p.diff w₁.step)

end
end Three.RightRead

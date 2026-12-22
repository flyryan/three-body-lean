import RightDriftData

/-! Recover all six drift coefficients and the six scaled differences. -/
namespace Three.RightDrift
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ : E}
variable [CharZero E]


variable (u₀ : Feed H t a b e d B S n A y i o)
  (v₀ : Parts H a d B S n A y i C f₁ q₁ u q)
  (w₀ : Corrections H n y i f₁ q₁ u q A₁ C₁ D₁)
include u₀ v₀ w₀

theorem entries : Entries H t a b e d (-2+S*A₁) (-q) (1+S*C₁) (-2+S*D₁)
    (d-a+2*C*(t^2*u)) (3*a+d-H (a-d)+2*C*(t^2*u*q)) (t^2*u) (t^2*u*q) := by
  have v : e/t^2=S*i:=by rw [u₀.cross,mul_div_cancel_left₀ _ (pow_ne_zero 2 u₀.clk.nz)]
  have k : b+e/t^2=C:=by rw [v,u₀.off,v₀.base];ring
  exact ⟨v₀.gap,mul_ne_zero (pow_ne_zero 2 u₀.clk.nz) (nonzero u₀ v₀),
    slope u₀ v₀,offset u₀ v₀,alpha u₀ v₀ w₀,by ring,gamma u₀ v₀ w₀,theta u₀ v₀ w₀,
    by rw [k],by rw [k]⟩

omit w₀ [CharZero E] in
theorem differences : RightRows.Order H t e d (-2+S*A₁) (-q) (1+S*C₁) (-2+S*D₁)
    (t^2*u) (t^2*u*q) S n A₁ (-q₁) (C₁-o) D₁ (o+i*(t^2*u)) (o+i*(t^2*u*q)) := by
  have v : e/t^2=S*i:=by rw [u₀.cross,mul_div_cancel_left₀ _ (pow_ne_zero 2 u₀.clk.nz)]
  exact ⟨u₀.nz,u₀.rate,by ring,by rw [v₀.drift];ring,by rw [u₀.low];ring,by ring,
    by rw [u₀.low,v];ring,by rw [u₀.low,v];ring⟩

end
end Three.RightDrift

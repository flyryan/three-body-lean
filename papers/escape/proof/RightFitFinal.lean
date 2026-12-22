import RightFitTerms

/-! Construct the exact row and all thirteen estimates from the displayed force expansions. -/
namespace Three.RightFit
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift RightStart RightRead
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E} {j₁ k₁ l₁ m₁ p₁ : E} {C₂ C₃ C₄ : SpaceRows.Row E}


variable [CharZero E] (u₀ : Feed H t a b e d B S n A y i o)
  (w₁ : Start G H t R B S n A y i o A₀ y₀ i₀ o₀)
include w₁

variable (w₂ : First B n A₀ y₀ i₀ f₀ q₀) (w₃ : Marks B n y₀ i₀ f₀ q₀ u₁ C₀ D₀)
include u₀ w₂ w₃

theorem construct (c : RightGram.Laws H t ρ W x a b e d J U T) :
    ∃ Y : SpaceRows.Row E, SpaceRows.System Y H ρ W x ∧
      Fit G R Y (values n u₁ (-q₀) (C₀-o₀) D₀ o₀ o₀) := by
  obtain ⟨C,f₁,q₁,u,q,v₀⟩:=RightStart.prepare u₀ w₁
  obtain ⟨A₁,C₁,D₁,w₀⟩:=RightDrift.corrections H n y i f₁ q₁ q (RightFactor.nonzero u₀ v₀)
  exact ⟨_,RightRows.equations c (RightDrift.entries u₀ v₀ w₀) (RightDrift.differences u₀ v₀),
    fits (RightRead.read u₀ w₁ v₀ w₂ w₀ w₃)
      (RightRead.corrections u₀ w₁ v₀ w₂ w₀ w₃) w₁.step w₁.rate⟩

end
end Three.RightFit

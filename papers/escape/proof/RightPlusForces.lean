import RightFitFinal

/-! Unit branch of the hypotenuse. Remove the apparent quadratic denominator. -/
namespace Three.RightPlus
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift RightStart RightRead RightFit 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E} {j₁ k₁ l₁ m₁ p₁ : E} {C₂ C₃ C₄ : SpaceRows.Row E}
variable [CharZero E]


def off (z h : E) := -h*(z^2+z+1)/(z^3*(z+1))
def sum (z B h : E) := off z h+B/z^3
def diag (z B h : E) := -(1-B+h+B/z^3)+h/z^3
def bottom (z h : E) := -h/z^3

variable (v₀ : RightSheet.Chart G H t z) (b₁ : H B=0) (d₁ : H h=0)
  (v₁ : B≠0)
include v₀

lemma factor (h : E) : RightPhysical.cross t z h=t^2*(t^3*off z h) := by
  have i : z+1≠0:=by rw [add_comm];exact (RightSheet.rational v₀.log.nz v₀.rel).1
  have j:=v₀.unit
  unfold RightPhysical.cross off
  field_simp
  linear_combination -h*t^3*(z^2+z+1)*v₀.rel

include b₁ in
theorem feed (h : E) : Feed H t
    (RightPhysical.left t z B h) (RightPhysical.mix t z B) (RightPhysical.cross t z h)
    (RightPhysical.right t z h) B (t^3) 3 (diag z B h) (sum z B h) (off z h) (bottom z h) := by
  refine ⟨v₀.log,b₁,pow_ne_zero 3 v₀.log.nz,?_,?_,?_,factor v₀ h,?_⟩
  · rw [pow_succ,pow_two,prodD v₀.log.law,prodD v₀.log.law t,v₀.log.moves]
    ring
  · unfold RightPhysical.left RightPhysical.right diag
    ring
  · unfold RightPhysical.mix sum
    ring
  unfold RightPhysical.right bottom
  ring

end
end Three.RightPlus

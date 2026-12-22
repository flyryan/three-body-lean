import RightPlusFinal

/-! Extract the first power of the leg on the opposite branch. -/
namespace Three.RightMinus
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift RightStart RightRead RightFit 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E} {j₁ k₁ l₁ m₁ p₁ : E} {C₂ C₃ C₄ : SpaceRows.Row E}
variable [CharZero E]


def off (z B : E) := B/2*(1/z^3-1)
def sum (t z B c : E) := off z B+t^2/c*(B/z^3)
def diag (t z B h c : E) := t^2/c*(-(1-B+h+B/z^3)+h/z^3)
def bottom (t z h c : E) := t^2/c*(-h/z^3)

variable (v₀ : RightSheet.Chart G H t (-z)) (b₁ : H B=0) (d₁ : H h=0)
  (c₁ : H c=0) (b₀ : B≠0) (c₀ : c≠0)
include v₀

include b₁ c₁ c₀ in
theorem feed (k : c*B=2*h) : Feed H t
    (RightPhysical.left t z B h) (RightPhysical.mix t z B) (RightPhysical.cross t z h)
    (RightPhysical.right t z h) B (t*c) 1 (diag t z B h c) (sum t z B c) (off z B)
    (bottom t z h c) := by
  have p : t*c*(t^2/c)=t^3:=by field_simp
  refine ⟨v₀.log,b₁,mul_ne_zero v₀.log.nz c₀,?_,?_,?_,?_,?_⟩
  · rw [prodD v₀.log.law,v₀.log.moves,c₁];ring
  · unfold RightPhysical.left RightPhysical.right diag
    rw [←mul_assoc (t*c),p];ring
  · unfold RightPhysical.mix sum
    rw [add_sub_cancel_left,←mul_assoc (t*c),p];ring
  · unfold RightPhysical.cross off
    linear_combination -(t^3*(1/z^3-1)/2)*k
  unfold RightPhysical.right bottom
  rw [←mul_assoc (t*c),p];ring

end
end Three.RightMinus

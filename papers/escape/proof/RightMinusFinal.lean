import RightMinusOrder

/-! The complete row at the negative formal zero. -/
namespace Three.RightMinus
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift RightStart RightRead RightFit 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E} {j₁ k₁ l₁ m₁ p₁ : E} {C₂ C₃ C₄ : SpaceRows.Row E}
variable [CharZero E]


lemma coefficients (B : E) :
    First B 1 0 (-B) (-B) (B/2) (-1) ∧
    Marks B 1 (-B) (-B) (B/2) (-1) (-1) (-2) 2 := by
  exact ⟨⟨by ring,by ring⟩,⟨by ring,by ring,by ring⟩⟩

def negative (E : Type) [Field E] : SpaceRows.Row E :=
  ⟨-2,-1,1,-2,-1,-1,6,3,12,-3,6,1,-6⟩

omit [CharZero E] in
lemma expand : values (1:E) (-1) (- -1) (-2-0) 2 0 0=negative E := by
  norm_num [negative,values,row,SpaceRows.Row.mk.injEq]

variable (v₀ : RightSheet.Chart G H t (-z)) (b₁ : H B=0) (d₁ : H h=0)
  (c₁ : H c=0) (b₀ : B≠0) (c₀ : c≠0)
include v₀

include b₁ d₁ b₀
theorem obtain_row (h₀ : h≠0)
    (u₀ : RightGram.Laws H t ρ W x (RightPhysical.left t z B h) (RightPhysical.mix t z B)
      (RightPhysical.cross t z h) (RightPhysical.right t z h) J U T) :
    ∃ Y : SpaceRows.Row E, SpaceRows.System Y H ρ W x ∧ Fit G t Y (negative E) := by
  have p:=v₀.log.law
  have k : H (2*h/B)=0:=by
    apply RightPhysical.divide p _ b₁ b₀
    rw [show (2:E)=1+1 by norm_num,prodD p,p.add,p.one,d₁];ring
  have w:=div_ne_zero (mul_ne_zero (by norm_num : (2:E)≠0) h₀) b₀
  obtain ⟨w₂,w₃⟩:=coefficients B
  rw [←expand]
  exact construct (feed v₀ b₁ k w (div_mul_cancel₀ _ b₀))
    (start v₀ b₁ d₁ k b₀ w) w₂ w₃ u₀

end
end Three.RightMinus

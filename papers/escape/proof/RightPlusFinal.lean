import RightPlusOrder

/-! The complete row at the positive formal zero. -/
namespace Three.RightPlus
noncomputable section
open Three RatioLocal RightNear RightRows RightSheet RightFactor RightDrift RightStart RightRead RightFit 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E} {G₁ C₁ L₁ Y₁ B₁ D₁ f₁ q₁ K₀ L₀ A₀ C₀ B₀ D₀ i₀ j₀ k₀ l₀ m₀ p₀ l m : E} {A₁ f₀ q₀ y₀ o₀ u₁ v₁ u₂ v₂ : E} {j₁ k₁ l₁ m₁ p₁ : E} {C₂ C₃ C₄ : SpaceRows.Row E}
variable [CharZero E]


theorem coefficients (m : 2*B*a=3*h) :
    First B 3 (-1) (B-3*h/2) (-(3*h/2)) (3*h/4) (a-3) ∧
    Marks B 3 (B-3*h/2) (-(3*h/2)) (3*h/4) (a-3) (-3*a) (-1-2*a) (15-8*a) := by
  exact ⟨⟨by ring,by linear_combination -(1/2)*m⟩,⟨by linear_combination -(3/4)*m,
    by linear_combination -m,by ring⟩⟩

def positive (a h : E) : SpaceRows.Row E :=
  ⟨-2,-1,1,-2,-1,-1,2*(a+6),-(a+6),87-38*a,-(a+6),39-16*a,3*a+h-2,-2*a+4*h-17⟩

omit [CharZero E] in
lemma expand (a h : E) : values 3 (-3*a) (-(a-3)) (-1-2*a- -h) (15-8*a) (-h) (-h)=
    positive a h := by
  simp only [positive,values,row,SpaceRows.Row.mk.injEq]
  refine ⟨trivial,trivial,trivial,trivial,trivial,trivial,?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

variable (v₀ : RightSheet.Chart G H t z) (b₁ : H B=0) (d₁ : H h=0)
  (b₀ : B≠0)
include v₀ b₁ d₁

include b₀
theorem obtain_row (p : 2*B*a=3*h)
    (u₀ : RightGram.Laws H t ρ W x (RightPhysical.left t z B h) (RightPhysical.mix t z B)
      (RightPhysical.cross t z h) (RightPhysical.right t z h) J U T) :
    ∃ Y : SpaceRows.Row E, SpaceRows.System Y H ρ W x ∧ Fit G (t^2) Y (positive a h) := by
  obtain ⟨w₂,w₃⟩:=coefficients p
  rw [←expand]
  exact construct (feed v₀ b₁ h) (start v₀ b₁ d₁ b₀) w₂ w₃ u₀

end
end Three.RightPlus

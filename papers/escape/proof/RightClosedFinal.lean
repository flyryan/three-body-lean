import RightClosedRatio

/-! Use the two charts of one orthogonal solution over the algebraic closure. -/
namespace Three.RightClosed
noncomputable section
open Three RatioLocal LineValue SpaceRows RightMass RightPhysical
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {ρ J U T W B : E}


theorem impossible [CharZero E] [IsAlgClosed E] (n : B≠0) (u : h≠0)
    (p : 2*B*a=3*h) (g : Allowed a h)
    (b : RightPhysical.System H t z B h ρ W x J U T) : False := by
  obtain ⟨k,j,f,e,l⟩:=b
  obtain ⟨G,q₀⟩:=RightSheet.sheet l.clk f e
  obtain ⟨Y,p₀⟩:=RightSheet.sheet l.clk (neg_ne_zero.mpr f) q₀.reverse
  obtain ⟨_,s₁,t₁⟩:=RightPlus.obtain_row q₀ k j n p l
  obtain ⟨_,s₂,t₂⟩:=RightMinus.obtain_row p₀ k j n u l
  obtain ⟨_,i⟩:=RightField.rational_field G
  have v:=RightField.transfer q₀ p₀ i t₂ s₂
  exact RightLift.in_field i v q₀ (q₀.same (same l.clk.law k j n p)) (q₀.same j) g t₁ s₁

end
end Three.RightClosed

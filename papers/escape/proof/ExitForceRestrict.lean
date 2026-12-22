import ExitForceOrbit

/-! Pull all constraints into the same finite extension. -/
namespace Three.ExitForce
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K} {R : Type} [Field R] [Algebra R E]


open LineAdjoin

theorem algebraic [IsAlgClosed K] [IsAlgClosed E] {α β γ δ : K} (m : Param i s j)
    (l : Law D) (d₀ : D s=1) (f₀ : ∀ k,D (i k)=0)
    (k₁ : SplitPair a b c d) (k₂ : SplitPair a b e f)
    (q : r^2=normSq s (i a) (i b)) (g₁ : x^2=normSq s (i c) (i d))
    (g₂ : y^2=normSq s (i e) (i f)) (n₀ : r≠0) (n₁ : x≠0) (n₂ : y≠0)
    (p : D (D z)=term s r (i g) (i h) + term s x (i α) (i β) + term s y (i γ) (i δ))
    (z₀ : AlgebraicOver j.fieldRange.subtype z) : g=0 := by
  obtain ⟨p₀,h₀,z₁⟩:=z₀
  have a₀ : IsAlgebraic j.fieldRange z:=⟨p₀,h₀,by rw [aeval_def];exact z₁⟩
  obtain ⟨S,t,w,u₁,u₂,u₃,hz⟩:=collect (radical m g₁) (radical m g₂) (radical m q) a₀
  obtain ⟨U,o,d₁,f₁,k⟩:=LineAdjoin.restrict S m l d₀ f₀
  apply ExitForce.finite (r:=⟨r,u₃⟩) (x:=⟨x,u₁⟩) (y:=⟨y,u₂⟩) (z:=⟨z,hz⟩)
    (α:=α) (β:=β) (γ:=γ) (δ:=δ) (h:=h)
    (base S) (LineAdjoin.parameter S) o d₁ f₁ k₁ k₂
  · apply (embedding S).injective
    simp only [normSq,map_add,map_pow,RingHom.comp_apply,coordinate_eq S m,constant_eq S m]
    exact q
  · apply (embedding S).injective
    simp only [normSq,map_add,map_pow,RingHom.comp_apply,coordinate_eq S m,constant_eq S m]
    exact g₁
  · apply (embedding S).injective
    simp only [normSq,map_add,map_pow,RingHom.comp_apply,coordinate_eq S m,constant_eq S m]
    exact g₂
  · exact (map_ne_zero (embedding S)).mp n₀
  · exact (map_ne_zero (embedding S)).mp n₁
  · exact (map_ne_zero (embedding S)).mp n₂
  apply (embedding S).injective
  simp only [term,map_div₀,map_pow,map_add,map_mul,RingHom.comp_apply,constant_eq S m,
    coordinate_eq S m,←k]
  exact p

end
end Three.ExitForce

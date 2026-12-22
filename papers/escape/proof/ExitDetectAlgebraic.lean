import ExitDetectSubfield

/-! Place a putative algebraic primitive and all three radii in one finite Galois field. -/
namespace Three.ExitDetect
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitRate ExitAlphabet ExitLift ExitFour
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b : Edge → ℝ} {r : Edge → E}
  {k : ℝ →+* K} {l : Edge} {ι : Type} [Fintype ι] {p : ι → Expr}


open LineAdjoin

theorem algebraic [IsAlgClosed K] [IsAlgClosed E] (m : Param i s j)
    (d : Law D) (t : D s=1) (f : ∀ z,D (i z)=0)
    (q : Roots (i.comp k) s r a b) (o : isolated l a) (u : same a b r)
    (rank : spans l p) (c : ι → K)
    (eq : D x=∑ e,i (c e)*run (i.comp k) s r a (p e))
    (alg : AlgebraicOver j.fieldRange.subtype x) : ∀ e,c e=0 := by
  obtain ⟨p₀,h₀,z₁⟩:=alg
  have a₀ : IsAlgebraic j.fieldRange x:=⟨p₀,h₀,by rw [aeval_def];exact z₁⟩
  obtain ⟨S,dim,gal,u₁,u₂,u₃,hx⟩:=ExitForce.collect
    (ExitForce.radical m (q.square .x)) (ExitForce.radical m (q.square .y))
    (ExitForce.radical m (q.square .z)) a₀
  have z (e) : r e∈S := by cases e <;> assumption
  obtain ⟨U,o₁,d₁,f₁,h⟩:=LineAdjoin.restrict S m d t f
  obtain ⟨q₁,u₀⟩:=down m q u S z
  apply ExitFour.finite (x:=(⟨x,hx⟩ : S)) (base S) (LineAdjoin.parameter S)
    o₁ d₁ f₁ q₁ o u₀ rank c
  apply (embedding S).injective
  rw [←h]
  have g : (embedding S).comp ((localMap S).comp (scalar K))=i :=
    RingHom.ext (constant_eq S m)
  rw [pass (k:=k) (embedding S) g (coordinate_eq S m) (r':=r) rfl]
  exact eq

end
end Three.ExitDetect

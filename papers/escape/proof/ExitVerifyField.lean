import ExitVerifyTest

/-! Restriction to a finite extension containing the radicals and the primitive. -/
namespace Three.ExitVerify
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitLift ExitAlphabet ExitPulse ExitRate ExitFour
variable {ι : Type} [Fintype ι] {p : ι → Expr} {l : Edge} {a b : Edge→ℝ}

open LineAdjoin ExitDetect

variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {r : Edge → E} {k : ℝ →+* K}


theorem field [IsAlgClosed K] [IsAlgClosed E] (m : Param i s j)
    (d : Law D) (t : D s=1) (f : ∀ z,D (i z)=0)
    (q : Roots (i.comp k) s r a b) (u : same a b r)
    (rank : certificate a b p) (c : ι → K)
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
  refine rank (R:=j.fieldRange) ⟨o₁,d₁,f₁,_,LineAdjoin.parameter S,base S⟩ q₁ u₀ c ⟨⟨x,hx⟩,?_⟩
  apply (embedding S).injective
  rw [←h]
  have g : (embedding S).comp ((localMap S).comp (scalar K))=i :=
    RingHom.ext (constant_eq S m)
  rw [pass (k:=k) (embedding S) g (coordinate_eq S m) (r':=r) rfl]
  exact eq

end
end Three.ExitVerify

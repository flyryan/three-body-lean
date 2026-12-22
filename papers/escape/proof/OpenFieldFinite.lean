import OpenSignsFinal

/-! Adjoin the two roots and the proposed primitive in a single finite normal extension. -/
namespace Three.OpenField
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitLift ExitAlphabet ExitFour OpenMasks
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {a b : Edge → ℝ} {r : Edge → E} {p : Expr}


open LineAdjoin

theorem field [IsAlgClosed K] [IsAlgClosed E] (m : Param i s j)
    (d : Law D) (t : D s=1) (f : ∀ z,D (i z)=0)
    (q : Roots (i.comp k) s r (dup a) (dup b)) (o : a .x ≠ a .y)
    (u : same (dup a) (dup b) r)
    (eq : D x=run (i.comp k) s (liftR (i.comp k) s r a) a p)
    (alg : IsAlgebraic j.fieldRange x) : vanishes p := by
  obtain ⟨S,dim,gal,u₁,u₂,u₃,hx⟩:=ExitForce.collect
    (ExitForce.radical m (q.square .x)) (ExitForce.radical m (q.square .y))
    (ExitForce.radical m (q.square .z)) alg
  have z (e) : r e∈S := by cases e <;> assumption
  obtain ⟨U,o₁,d₁,f₁,h⟩:=LineAdjoin.restrict S m d t f
  obtain ⟨q₁,u₀⟩:=ExitDetect.down m q u S z
  refine OpenSigns.finite (base S) (LineAdjoin.parameter S) o₁ d₁ f₁ q₁ o u₀ (x:=⟨x,hx⟩) ?_
  apply (embedding S).injective
  rw [←h]
  have g : (embedding S).comp ((localMap S).comp (scalar K))=i :=
    RingHom.ext (constant_eq S m)
  rw [passR (embedding S) (w:=i.comp k) (y:=r)
    (show _ from congrArg (fun e:K →+* E=>e.comp k) g) (coordinate_eq S m) rfl]
  exact eq

end
end Three.OpenField

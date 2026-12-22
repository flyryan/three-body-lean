import OpenSignsPlace

/-! Four coefficient tests in any finite Galois extension of the rational clock. -/
namespace Three.OpenSigns
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitLift ExitAlphabet ExitFour OpenMasks
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {a b : Edge → ℝ} {r : Edge → E} {p : Expr}
  {P : LineValue.Point K E} {R : Type} [Field R] [Algebra R E]
  [FiniteDimensional R E] [IsGalois R E]


theorem finite [IsAlgClosed K] (base : Base R j) (m : Param i s j)
    (d : Law D) (t : D s=1) (f : ∀ w,D (i w)=0)
    (q : Roots (i.comp k) s r (dup a) (dup b))
    (o : a .x ≠ a .y) (u : same (dup a) (dup b) r)
    (eq : D x=run (i.comp k) s (liftR (i.comp k) s r a) a p) :
    vanishes p := by
  have ch:=LinePlaces.charts m base.finite d t f
  obtain ⟨P,rfl,z⟩:=ch.back
  intro g h v w
  obtain ⟨σ,y⟩:=choose base m ch.nonzero z.full z.vanish q (isolate o) u v w
  let U : E →+* E := σ.toRingHom
  have b₀ : U.comp P.i=P.i := by
    ext x
    exact base.fixed σ ⟨_,m.base x⟩
  have s₀ : U s=s:=base.fixed σ ⟨_,m.var⟩
  have q₁:=(push U b₀ s₀ rfl q u).1
  refine vanish d t f ch.nonzero z q₁ v w y (x:=σ x) ?_
  rw [←LineConjugates.commute base m d t f σ x,eq]
  exact passR U (show U.comp (P.i.comp k) = P.i.comp k from
    congrArg (fun e:K →+* E=>e.comp k) b₀) s₀ rfl a p

end
end Three.OpenSigns

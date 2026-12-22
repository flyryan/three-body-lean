import ExitFourPass

/-! Only a trivial linear combination can be a derivative in a finite clock field. -/
namespace Three.ExitFour
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitAlphabet ExitLift
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b : Edge → ℝ} {r : Edge → E}
  {k : ℝ →+* K} {l : Edge} {ι : Type} [Fintype ι] {p : ι → Expr} {R : Type} [Field R] [Algebra R E]
  [FiniteDimensional R E] [IsGalois R E]


theorem finite [IsAlgClosed K] (base : Base R j) (m : Param i s j)
    (d : Law D) (t : D s=1) (f : ∀ z,D (i z)=0)
    (q : Roots (i.comp k) s r a b) (o : isolated l a) (u : same a b r)
    (rank : spans l p) (c : ι → K)
    (eq : D x=∑ e,i (c e)*run (i.comp k) s r a (p e)) : ∀ e,c e=0 := by
  apply rank.extend k c
  have ch:=LinePlaces.charts m base.finite d t f
  obtain ⟨P,rfl,z⟩:=ch.back
  intro g h v w
  obtain ⟨σ,y⟩:=choose base m ch.nonzero z.full z.vanish q o u v w
  let U : E →+* E := σ.toRingHom
  have b₀ : U.comp P.i=P.i := by
    ext x
    exact base.fixed σ ⟨_,m.base x⟩
  have s₀ : U s=s:=base.fixed σ ⟨_,m.var⟩
  have q₁:=(push U b₀ s₀ rfl q u).1
  refine ExitAlphabet.obstruction d t f ch.nonzero z z.vanish q₁.square y
    (masks_sq l v w) p c (x:=σ x) ?_
  rw [←LineConjugates.commute base m d t f σ x,eq]
  exact pass U b₀ s₀ rfl p c

end
end Three.ExitFour

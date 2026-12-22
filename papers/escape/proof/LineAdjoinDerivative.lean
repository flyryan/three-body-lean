import LineAdjoinParameter

/-! Construct the derivative on a finite subfield and verify agreement with the ambient derivative. -/
namespace Three.LineAdjoin
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x A B : E} {D T : E → E} {i : K →+* E} {j : FieldOf K →+* E}


variable (S : IntermediateField j.fieldRange E)

omit [CharZero K] [CharZero E] in
theorem inside [FiniteDimensional j.fieldRange S] (x : S) :
    AlgebraicOver j.fieldRange.subtype (embedding S x) := by
  obtain ⟨p,o,h⟩ := Algebra.IsAlgebraic.isAlgebraic (R:=j.fieldRange) x
  rw [aeval_def] at h
  have g := congrArg (embedding S) h
  rw [hom_eval₂,map_zero] at g
  exact ⟨p,o,g⟩

theorem local_law :
    ∃ U, Law U ∧ U (localMap S (coordinate K))=1 ∧ ∀ c, U (localMap S (scalar K c))=0 := by
  obtain ⟨δ,g,h,v⟩ := (LineChart.parameter K).variable_deriv
  obtain ⟨U,w,p⟩ := extend_rule (localMap S).injective (g.post (localMap S))
  refine ⟨U,w,?_,fun c => ?_⟩
  · rw [p,Function.comp_apply,coordinate,h,map_one]
  rw [p,Function.comp_apply,scalar,RingHom.comp_apply,v,map_zero]

theorem restrict [FiniteDimensional j.fieldRange S]
    (m : Param i s j) (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0) :
    ∃ U, Law U ∧ U (localMap S (coordinate K))=1 ∧ (∀ c, U (localMap S (scalar K c))=0) ∧
      ∀ x, D (embedding S x) = embedding S (U x) := by
  obtain ⟨U,r,a,b⟩ := local_law S
  obtain ⟨V,h,q⟩ := extend_rule (embedding S).injective (r.post (embedding S))
  have z : V s=1 := by rw [←coordinate_eq S m,q,Function.comp_apply,a,map_one]
  have x (c) : V (i c)=0 := by rw [←constant_eq S m,q,Function.comp_apply,b,map_zero]
  have y := LineConjugates.vanishes m (l.minus h) (sub_eq_zero.mpr (d.trans z.symm))
    (fun c => sub_eq_zero.mpr ((f c).trans (x c).symm))
  refine ⟨U,r,a,b,fun t => ?_⟩
  have k := (inside S t).fixed (l.minus h) (fun c => y _ c.property)
  exact (sub_eq_zero.mp k).trans (q t)

end
end Three.LineAdjoin

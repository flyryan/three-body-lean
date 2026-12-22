import LineConjugatesFinal

/-! Take all roots of the minimal equation of just the first gap. -/
namespace Three.LineAdjoin
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x A B : E} {D T : E → E} {i : K →+* E} {j : FieldOf K →+* E}


omit [CharZero E] in
theorem split {R : Type*} [Field R] [CharZero R] [Algebra R E] [IsAlgClosed E]
    (v : IsAlgebraic R x) :
    ∃ S : IntermediateField R E, FiniteDimensional R S ∧ IsGalois R S ∧ x∈S := by
  let p := minpoly R x
  let S := IntermediateField.adjoin R (p.rootSet E)
  let _ : IsSplittingField R S p := IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits _)
  let _ : FiniteDimensional R S := IsSplittingField.finiteDimensional S p
  let _ : Normal R S := Normal.of_isSplittingField (p:=p)
  refine ⟨S,inferInstance,IsGalois.mk,IntermediateField.subset_adjoin R _ ?_⟩
  exact (mem_rootSet_of_ne (minpoly.ne_zero v.isIntegral)).mpr (minpoly.aeval R x)

end
end Three.LineAdjoin

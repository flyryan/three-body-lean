import ExitForceFinite

/-! A finite Galois subfield containing three radicals and a hypothetical second primitive. -/
namespace Three.ExitForce
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K} {R : Type} [Field R] [Algebra R E]


omit [CharZero E] in
lemma both [CharZero R] [IsAlgClosed E] (x₀ : IsAlgebraic R x) (y₀ : IsAlgebraic R y) :
    ∃ S : IntermediateField R E,FiniteDimensional R S ∧ Normal R S ∧ x∈S ∧ y∈S := by
  obtain ⟨S,h,r,n⟩:=LineAdjoin.split x₀
  obtain ⟨T,k,g,m⟩:=LineAdjoin.split y₀
  have u : S ≤ S ⊔ T:=le_sup_left
  have v : T ≤ S ⊔ T:=le_sup_right
  exact ⟨S⊔T,IntermediateField.finiteDimensional_sup S T,
    IntermediateField.normal_sup R E S T,u n,v m⟩

omit [CharZero E] in
lemma collect [CharZero R] [IsAlgClosed E]
    (x₀ : IsAlgebraic R x) (y₀ : IsAlgebraic R y)
    (r₀ : IsAlgebraic R r) (z₀ : IsAlgebraic R z) :
    ∃ S : IntermediateField R E,FiniteDimensional R S ∧ IsGalois R S ∧ x∈S ∧ y∈S ∧ r∈S ∧ z∈S := by
  obtain ⟨S,h,p,x₁,y₁⟩:=both x₀ y₀
  obtain ⟨T,k,q,r₁,z₁⟩:=both r₀ z₀
  have u : S ≤ S ⊔ T:=le_sup_left
  have v : T ≤ S ⊔ T:=le_sup_right
  let _ := IntermediateField.finiteDimensional_sup S T
  let _ := IntermediateField.normal_sup R E S T
  exact ⟨S⊔T,inferInstance,IsGalois.mk,u x₁,u y₁,v r₁,v z₁⟩

omit [CharZero E] [CharZero K] in
lemma radical (m : Param i s j) (q : r^2=normSq s (i a) (i b)) :
    IsAlgebraic j.fieldRange r := by
  apply IsAlgebraic.of_pow (show 0<2 by decide)
  rw [q]
  let t : j.fieldRange:=⟨_,basic m a b⟩
  exact (isIntegral_algebraMap (A:=E) (R:=j.fieldRange) (x:=t)).isAlgebraic

end
end Three.ExitForce

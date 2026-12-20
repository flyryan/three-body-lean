import LineRingPlace

/-! Choose a prime over the parameter zero on a finite cover of the affine line. -/
namespace Three.LineRing
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue


variable (K E : Type*) [Field K] [Field E] [Algebra K[X] E]

theorem above (A : Type*) [CommRing A] [IsDedekindDomain A] [Algebra K[X] A]
    [Algebra A E] [IsFractionRing A E] [IsScalarTower K[X] A E] [Module.Finite K[X] A]
    (inj : Function.Injective (algebraMap K[X] E)) :
    ∃ P : LineValue.Point K E, P.i=(algebraMap K[X] E).comp C ∧
      Value P (algebraMap K[X] E X) 0 ∧ Place A P := by
  have k : Function.Injective (algebraMap K[X] A) := by
    intro x y h
    apply inj
    rw [IsScalarTower.algebraMap_apply K[X] A E,h,←IsScalarTower.algebraMap_apply]
  let : FaithfulSMul K[X] A := (faithfulSMul_iff_algebraMap_injective ..).mpr k
  let : Algebra.IsIntegral K[X] A := Algebra.IsIntegral.of_finite _ _
  let I := Ideal.span ({X} : Set K[X])
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  obtain ⟨J,hm,hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=A) I
  have v := (Ideal.mem_of_liesOver J I X).mp (Ideal.subset_span (Set.mem_singleton _))
  have n := (map_ne_zero_iff _ k).mpr X_ne_zero
  rw [IsScalarTower.algebraMap_apply K[X] A E X]
  apply localize J _ n v
  intro c
  exact ⟨_,IsScalarTower.algebraMap_apply K[X] A E (C c)⟩

theorem finite_cover (R : Type*) [Field R] [CharZero R] [Algebra K[X] R]
    [IsFractionRing K[X] R] [Algebra R E] [IsScalarTower K[X] R E] [FiniteDimensional R E] :
    Module.Finite K[X] (integralClosure K[X] E) ∧
      ∃ P : LineValue.Point K E, P.i=(algebraMap K[X] E).comp C ∧
      Value P (algebraMap K[X] E X) 0 ∧ Place (integralClosure K[X] E) P := by
  let A := integralClosure K[X] E
  let : IsFractionRing A E := IsIntegralClosure.isFractionRing_of_finite_extension K[X] R E A
  let : IsDedekindDomain A := IsIntegralClosure.isDedekindDomain K[X] R E A
  let h : Module.Finite K[X] A := IsIntegralClosure.finite K[X] R E A
  refine ⟨h,above K E A ?_⟩
  rw [IsScalarTower.algebraMap_eq K[X] R E]
  exact (algebraMap R E).injective.comp (IsFractionRing.injective K[X] R)

end
end Three.LineRing

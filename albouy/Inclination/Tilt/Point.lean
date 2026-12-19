module

public import Tilt.Floor
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! A discrete place with controlled differentiation above any transcendental coordinate. -/
@[expose] public section
noncomputable section
namespace Tilt.Place
open Polynomial IntermediateField

variable {F B A : Type} [Field F] [Field B] [CharZero B]

theorem origin_aux [CommRing A] [IsDedekindDomain A] [Algebra A F] [IsFractionRing A F]
    [Algebra B[X] A] [Algebra.IsIntegral B[X] A] [FaithfulSMul B[X] A]
    (b : B →+* F) (hc : ∀ z, algebraMap A F (algebraMap B[X] A (C z)) = b z) :
    ∃ P : Place F, P.Origin (algebraMap A F) b := by
  let J : Ideal B[X] := Ideal.span {X}
  have : J.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  obtain ⟨q,-,hq,eq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral J (⊥ : Ideal A)
    (by rw [Ideal.under_bot]; exact bot_le)
  have hx : algebraMap B[X] A X ∈ q := by
    rw [← Ideal.mem_under,eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hn : q ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hx
    exact X_ne_zero ((FaithfulSMul.algebraMap_injective B[X] A) (hx.trans (map_zero _).symm))
  obtain ⟨P,hP,hv⟩ := from_prime (F:=F) ((algebraMap B[X] A).comp C) hn
  exact ⟨P,hP,hc,hv _ hx⟩

variable [Algebra B F] {t : F} (D : Derivation ℤ F F)

structure Point (P : Place F) (b : B →+* F) (D : Derivation ℤ F F) (t : F) : Prop where
  inside : ∀ z, b z ∈ P.O
  zero : P.At t 0 0
  tame : P.Tangent D ∨ Nonempty (P.Ram D)

theorem point_aux (K : Type) [Field K] [CharZero K]
    [Algebra B[X] K] [Algebra B[X] F] [Algebra K F] [IsScalarTower B[X] K F]
    [IsFractionRing B[X] K] [FiniteDimensional K F]
    (he : ∀ p : B[X], algebraMap B[X] F p = aeval t p)
    (hs : ∀ z : B, ∃ u : B, D (algebraMap B F z) = algebraMap B F u) :
    ∃ P : Place F, P.Point (algebraMap B F) D t := by
  let S := integralClosure B[X] F
  have : IsFractionRing S F := integralClosure.isFractionRing_of_finite_extension K F
  have : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain B[X] K F S
  have : Module.Finite B[X] S := IsIntegralClosure.finite B[X] K F S
  have hinj : Function.Injective (algebraMap B[X] F) := by
    rw [IsScalarTower.algebraMap_eq B[X] K F]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective B[X] K)
  have : FaithfulSMul B[X] S := (faithfulSMul_iff_algebraMap_injective B[X] S).mpr
    (fun x y h => hinj (by rw [IsScalarTower.algebraMap_apply B[X] S F, h,
      ← IsScalarTower.algebraMap_apply B[X] S F]))
  obtain ⟨P,hP⟩ := origin_aux (A:=S) (algebraMap B F) (fun z => by
    rw [← IsScalarTower.algebraMap_apply B[X] S F, he, aeval_C])
  have h := hP.van
  rw [← IsScalarTower.algebraMap_apply B[X] S F, he, aeval_X] at h
  refine ⟨P,hP.incl,h,hP.dichotomy ?_⟩
  intro z
  obtain ⟨u,hu⟩ := hs z
  exact hu.symm ▸ hP.incl u

set_option maxHeartbeats 900000 in
theorem point [FiniteDimensional (adjoin B {t}) F] (ht : Transcendental B t)
    (hs : ∀ z : B, ∃ u : B, D (algebraMap B F z) = algebraMap B F u) :
    ∃ P : Place F, P.Point (algebraMap B F) D t := by
  let K := IntermediateField.adjoin B ({t} : Set F)
  let x : K := ⟨t,IntermediateField.mem_adjoin_simple_self _ _⟩
  let := (aeval (R:=B) x).toRingHom.toAlgebra
  let := (aeval (R:=B) t).toRingHom.toAlgebra
  have he (p : B[X]) : algebraMap B[X] F p = algebraMap K F (algebraMap B[X] K p) :=
    aeval_algHom_apply K.val x p
  have : IsScalarTower B[X] K F := IsScalarTower.of_algebraMap_eq he
  have : FaithfulSMul B[X] K := (faithfulSMul_iff_algebraMap_injective B[X] K).mpr
    (fun u v huv => (transcendental_iff_injective.mp ht) (by
      change algebraMap B[X] F u = algebraMap B[X] F v
      rw [he,he,huv]))
  have : IsFractionRing B[X] K := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff B _).mp z.property
    refine ⟨p,q, K.val.injective ?_⟩
    rw [map_div₀]
    change K.val z = algebraMap K F (algebraMap B[X] K p) / algebraMap K F (algebraMap B[X] K q)
    rw [← he,← he]
    exact h
  exact point_aux D K (fun p => rfl) hs

end Tilt.Place

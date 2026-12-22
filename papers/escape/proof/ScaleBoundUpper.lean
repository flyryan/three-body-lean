import ScaleBoundReduction

/-! One polynomial variable increases a prime height by at most one. -/
namespace Three.ScaleBound
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Polynomial
variable {A : Type} [CommRing A] [IsNoetherianRing A] {P : Ideal A[X]}
open scoped nonZeroDivisors


lemma quotient_height (p : P.IsPrime) :
    P.height≤(base P).height+(P.map (reduceBy P)).height := by
  have := base_prime p
  have : P.LiesOver (base P) := ⟨rfl⟩
  have h := Ideal.height_le_height_add_of_liesOver (base P) P
  have v : (base P).map (algebraMap A A[X])=RingHom.ker (reduceBy P) := by
    rw [reduceBy,Polynomial.ker_mapRingHom,Ideal.mk_ker]
    rfl
  rw [v] at h
  let e := RingHom.quotientKerEquivOfSurjective (onto P)
  have g : e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker (reduceBy P)))=reduceBy P :=
    RingHom.ext fun _ => RingHom.quotientKerEquivOfSurjective_apply_mk (onto P) _
  rw [←e.height_map (P.map (Ideal.Quotient.mk (RingHom.ker (reduceBy P))))] at h
  change _≤_+(Ideal.map e.toRingHom (P.map _)).height at h
  rwa [Ideal.map_map,g] at h

attribute [local instance] Polynomial.algebra in
lemma upper (p : P.IsPrime) : P.height≤(base P).height+1 := by
  have := base_prime p
  have := reduced_prime p
  let K := FractionRing (reduced P)
  let M := Submonoid.map C (reduced P)⁰
  let Q := P.map (reduceBy P)
  have : IsLocalization M K[X] := Polynomial.isLocalization _ _
  have e := IsLocalization.isPrime_of_isPrime_disjoint M K[X] Q
    (reduced_prime p) (disjoint p)
  have d := Ideal.height_le_ringKrullDim_of_isPrime (I:=Q.map (algebraMap (reduced P)[X] K[X]))
  rw [Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add,
    IsLocalization.height_map_of_disjoint M Q (disjoint p)] at d
  exact (quotient_height p).trans (add_le_add le_rfl (WithBot.coe_le_coe.mp d))

end
end Three.ScaleBound

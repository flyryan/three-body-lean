import FreedomFibre

/-! A zero-dimensional generic velocity fibre gives a genuine
equation on each velocity coordinate with polynomial coefficients
in the positions. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open MvPolynomial Restriction
attribute [local instance] MvPolynomial.algebraMvPolynomial

lemma univariate {A K : Type} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] {I : Ideal (Poly K)}
    (h : I.IsMaximal) (i : Idx) :
    ∃ f : Polynomial A, f≠0 ∧
     Polynomial.eval₂ (C.comp (algebraMap A K)) (X i) f∈I := by
  let : Field (Poly K ⧸ I) := Ideal.Quotient.field I
  have : Algebra.IsAlgebraic K (Poly K ⧸ I) := by
    rw [Algebra.isAlgebraic_iff_isIntegral,←algebraMap_isIntegral_iff]
    exact comp_C_integral_of_surjective_of_isJacobsonRing (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
  obtain ⟨f,n,z⟩ := (IsFractionRing.isAlgebraic_iff A K (Poly K ⧸ I)).mpr
    (Algebra.IsAlgebraic.isAlgebraic (R:=K) (Ideal.Quotient.mk I (X i)))
  refine ⟨f,n,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [Polynomial.hom_eval₂]
  rw [Polynomial.aeval_def] at z
  exact z

variable {P : Ideal Cartesian}

lemma faithful (p : P.IsPrime) {x : Cartesian} :
    fibreIn P (reduceBy P x)∈fibre P ↔ x∈P := by
  have := base_prime p
  have g := IsLocalization.under_map_of_isPrime_disjoint (denominators P) (Poly (FieldAt P))
    (reduced_prime p) (disjoint p)
  change reduceBy P x∈(fibre P).under (Poly (reduced P)) ↔ _
  rw [fibre,g,still]

def constrains (P : Ideal Cartesian) (i : Idx) : Prop :=
  ∃ f : Polynomial R, f.map (Ideal.Quotient.mk (base P))≠0 ∧
    Polynomial.eval₂ C (X i) f∈P

theorem eliminate (p : P.IsPrime) (k : (base P).height+6≤P.height) (i : Idx) :
    constrains P i := by
  have := base_prime p
  obtain ⟨f,n,b⟩ := univariate (A:=reduced P) (maximal p k) i
  obtain ⟨g,rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk (base P))
    Ideal.Quotient.mk_surjective f
  refine ⟨g,n,(faithful p).mp ?_⟩
  rw [Polynomial.eval₂_map] at b
  rw [Polynomial.hom_eval₂,Polynomial.hom_eval₂,fibreIn,MvPolynomial.algebraMap_def,
    reduceBy,map_X,map_X]
  have e :
      (MvPolynomial.map (σ:=Idx) (algebraMap (reduced P) (FieldAt P))).comp
        ((MvPolynomial.map (Ideal.Quotient.mk (base P))).comp C)=
      (C.comp (algebraMap (reduced P) (FieldAt P))).comp (Ideal.Quotient.mk (base P)) := by
    apply RingHom.ext
    intro t
    rw [RingHom.comp_apply,RingHom.comp_apply,map_C,map_C];rfl
  rw [e]
  exact b

end
end Three.RealPhase.Data.Freedom

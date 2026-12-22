import LineRingPoint

/-! Localize at a nonzero prime of the integral model. -/
namespace Three.LineRing
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero E] {i : K →+* E} {x y z : E} {S : Subring E}


variable {A : Type*} [CommRing A] [Algebra A E]

structure Place (A : Type*) [CommRing A] [Algebra A E] (P : LineValue.Point K E) : Prop where
  keep : ∀ a : A, algebraMap A E a ∈ P.S
  fraction : ∀ x ∈ P.S, ∃ a b : A, algebraMap A E b ≠ 0 ∧
    (algebraMap A E b)⁻¹ ∈ P.S ∧ x*algebraMap A E b=algebraMap A E a

omit [CharZero E] in
theorem localize [IsDedekindDomain A] [IsFractionRing A E]
    (I : Ideal A) [I.IsPrime] (v : A) (n : v≠0) (h : v∈I)
    (g : ∀ k, ∃ a : A, i k=algebraMap A E a) :
    ∃ P : LineValue.Point K E, P.i=i ∧ Value P (algebraMap A E v) 0 ∧ Place A P := by
  have hn : I≠⊥ := fun e => n (by simpa only [e,Ideal.mem_bot] using h)
  let S := Localization.subalgebra.ofField E I.primeCompl I.primeCompl_le_nonZeroDivisors
  let : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hn S
  have c : ∀ k, i k∈S := fun k => by
    obtain ⟨a,e⟩ := g k
    exact e.symm ▸ S.algebraMap_mem a
  obtain ⟨P,l,j⟩ := from_DVR S.toSubring i c (covered S.toSubring S.algebraMap_mem)
  refine ⟨P,j,Value.small.mpr ?_,?_⟩
  · have r : algebraMap A E v ∈ P.S := l.symm ▸ S.algebraMap_mem v
    rcases P.loc.decide r with b|b
    · rw [l] at b
      have m := (IsLocalization.AtPrime.to_map_mem_maximal_iff S I v).mpr h
      have f : algebraMap A S v ≠ 0 :=
        (map_ne_zero_iff _ (IsLocalization.injective S I.primeCompl_le_nonZeroDivisors)).mpr n
      exact False.elim ((IsLocalRing.mem_maximalIdeal _).mp m
        ((unit_iff (S:=S.toSubring) (a:=algebraMap A S v) f).mpr b))
    exact b
  constructor
  · rw [l]
    exact S.algebraMap_mem
  intro x t
  rw [l] at t ⊢
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj I.primeCompl (⟨x,t⟩:S)
  have u : IsUnit (algebraMap A S b.val) := IsLocalization.map_units S b
  refine ⟨a,b.val,?_,(unit_iff (S:=S.toSubring) (a:=algebraMap A S b.val) u.ne_zero).mp u,?_⟩
  · exact fun w => u.ne_zero (Subtype.ext w)
  exact congrArg Subtype.val e

end
end Three.LineRing

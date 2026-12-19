module

public import Tilt.Dvr

/-! A point above a nonzero prime, with fraction witnesses. -/
@[expose] public section
noncomputable section
namespace Tilt.Place
open IsLocalRing IsDiscreteValuationRing

variable {F B A : Type} [Field F] [Field B] [CharZero B] [CommRing A]

structure Local (P : Place F) (c : A →+* F) : Prop where
  inside : ∀ z, c z ∈ P.O
  fraction : ∀ x ∈ P.O, ∃ a b : A, x*c b = c a ∧ c b ≠ 0 ∧ (c b)⁻¹ ∈ P.O

theorem from_prime [IsDedekindDomain A] [Algebra A F] [IsFractionRing A F]
    (b : B →+* A) {q : Ideal A} [q.IsPrime] (hq : q ≠ ⊥) :
    ∃ P : Place F, P.Local (algebraMap A F) ∧
      ∀ x ∈ q, P.At (algebraMap A F x) 0 0 := by
  let S := Localization.subalgebra F q.primeCompl q.primeCompl_le_nonZeroDivisors
  let : IsLocalization.AtPrime S q := inferInstanceAs (IsLocalization q.primeCompl S)
  let : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hq S
  let e := (residue S).comp ((algebraMap A S).comp b)
  let : CharZero (ResidueField S) := (RingHom.charZero_iff e.injective).mp inferInstance
  have : IsFractionRing S.toSubring F := inferInstanceAs (IsFractionRing S F)
  obtain ⟨P,hP,u⟩ := of_dvr S.toSubring
  have inc (x : A) : algebraMap A F x ∈ P.O := by
    rw [hP]
    exact S.algebraMap_mem x
  refine ⟨P, ⟨inc, ?_⟩, ?_⟩
  · intro x hx
    rw [hP] at hx
    obtain ⟨⟨a,s⟩,eq⟩ := IsLocalization.surj q.primeCompl (⟨x,hx⟩ : S)
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units S s)
    have hv' : algebraMap A F s.val * (v : F) = 1 :=
      congrArg (fun w : S => (w:F)) hv
    refine ⟨a,s.val,congrArg (fun w : S => (w:F)) eq, left_ne_zero_of_mul_eq_one hv',?_⟩
    rw [← eq_inv_of_mul_eq_one_right hv',hP]
    exact v.property
  · intro x hx
    apply (u (algebraMap A S x)).mpr
    exact fun h => ((IsLocalization.AtPrime.isUnit_to_map_iff S q x).mp h) hx

end Tilt.Place

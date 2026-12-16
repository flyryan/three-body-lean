module

public import ThreeBody.SpaceRarityPairTowerTest

/-! # Uniqueness of the intermediate field of index two -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical.Tower
open IntermediateField Module Polynomial

variable {K L F : IntermediateField ℚ ℝ}

lemma normal_inside (h : Tower K L) (b : F ≤ L) [IsGalois ℚ F] : F ≤ K := by
  intro z hz
  let v : F := ⟨z,hz⟩
  apply h.trapped (b hz)
  have hh := (IsGalois.splits ℚ v).map F.val.toRingHom
  have hq : F.val.toRingHom.comp (algebraMap ℚ F) = algebraMap ℚ ℝ :=
    F.val.comp_algebraMap
  rw [Polynomial.map_map, hq] at hh
  rw [←minpoly.algHom_eq F.val F.val.injective v] at hh
  exact hh

lemma nonnormal (h : Tower K L) : ¬IsGalois ℚ L := by
  intro hi
  have he := le_antisymm (h.normal_inside (le_refl L)) h.base
  have hu := h.size
  rw [he] at hu
  exact h.prime.ne_zero (by omega)

/-- An automorphism-invariant element belongs to every index-two field. -/
lemma fixed_mem (h : Tower K L) (b : F ≤ L) (e : finrank ℚ F=finrank ℚ K)
    (a : L) (ha : ∀ f : L ≃ₐ[ℚ] L, f a = a) : (a:ℝ) ∈ F := by
  let _ := (IntermediateField.inclusion b).toAlgebra
  have : Algebra.IsQuadraticExtension F L := by
    apply Algebra.IsQuadraticExtension.mk
    apply Nat.eq_of_mul_eq_mul_left (show 0 < finrank ℚ F from e.symm ▸ h.prime.pos)
    rw [finrank_mul_finrank, h.size, e]
  obtain ⟨w, hw⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=F) a).mpr
    (fun f => ha (f.restrictScalars ℚ))
  rw [←hw]
  exact w.property

lemma lower (h : Tower K L) (a : F ≤ K) : F=⊥ ∨ F=K := by
  have : FiniteDimensional ℚ K := finite_of_finrank_pos h.prime.pos
  rcases (Nat.dvd_prime h.prime).mp (finrank_dvd_of_le_right a) with he|he
  · exact Or.inl (IntermediateField.finrank_eq_one_iff.mp he)
  exact Or.inr (eq_of_le_of_finrank_eq a he)

/-- The prime-degree field is the unique intermediate field of index two. -/
lemma unique (h : Tower K L) (b : F ≤ L) (e : finrank ℚ F=finrank ℚ K) :
    F=K := by
  have : FiniteDimensional ℚ L := h.finite
  rcases h.lower (inf_le_left : K ⊓ F ≤ K) with hi|hi
  · exfalso
    apply h.nonnormal
    apply IsGalois.of_fixedField_eq_bot
    apply le_bot_iff.mp
    intro a ha
    have hs : ∀ f : L ≃ₐ[ℚ] L, f a = a :=
      fun f => (mem_fixedField_iff _ _).mp ha f (by trivial)
    have hx : (a:ℝ) ∈ K ⊓ F := ⟨h.fixed_mem h.base rfl a hs,h.fixed_mem b e a hs⟩
    rw [hi,IntermediateField.mem_bot] at hx
    obtain ⟨c, hc⟩ := hx
    exact IntermediateField.mem_bot.mpr ⟨c,Subtype.ext hc⟩
  have : FiniteDimensional ℚ F := finite_of_finrank_pos (h.prime.pos.trans_eq e.symm)
  exact (eq_of_le_of_finrank_eq (inf_eq_left.mp hi) e.symm).symm

end Critical.Tower

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution

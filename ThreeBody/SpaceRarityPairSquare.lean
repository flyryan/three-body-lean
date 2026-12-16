module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Basic.Real.Basic

/-! # A negative conjugate forces a quadratic extension of a prime degree field -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open IntermediateField Module Polynomial

variable {K : IntermediateField ℚ ℝ} {z : ℝ} {y : K} {σ : K →ₐ[ℚ] ℝ}

/-- The sign in one conjugate field prevents the square root from lying
in the original real field. -/
lemma escape (hz : (y:ℝ)=z^2) (hs : σ y < 0) : z ∉ K := by
  intro h
  have he : y = (⟨z,h⟩ : K)^2 := Subtype.ext hz
  rw [he, map_pow] at hs
  exact (sq_nonneg _).not_gt hs

lemma generates [FiniteDimensional ℚ K] (hp : Nat.Prime (finrank ℚ K))
    (hz : (y:ℝ)=z^2) (hs : σ y < 0) : ℚ⟮z^2⟯=K := by
  have hle : ℚ⟮z^2⟯ ≤ K := adjoin_simple_le_iff.mpr (hz ▸ y.property)
  apply eq_of_le_of_finrank_eq hle
  rcases (Nat.dvd_prime hp).mp (finrank_dvd_of_le_right hle) with h|h
  · obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp (finrank_adjoin_simple_eq_one_iff.mp h)
    have he : y = algebraMap ℚ K r := by
      apply Subtype.ext
      rw [hz, ←hr]
      exact IsScalarTower.algebraMap_apply ℚ K ℝ r
    rw [he, σ.commutes, hr] at hs
    exact ((sq_nonneg _).not_gt hs).elim
  exact h

lemma doubles (hz : (y:ℝ)=z^2) (hs : σ y < 0) :
    finrank K K⟮z⟯=2 := by
  have hm : (X^2-C y).Monic := monic_X_pow_sub_C y (by decide)
  have he : aeval z (X^2-C y) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.mpr hz.symm
  have hint : IsIntegral K z := ⟨_,hm,he⟩
  have : FiniteDimensional K K⟮z⟯ := adjoin.finiteDimensional hint
  have hu : finrank K K⟮z⟯ ≤ 2 := by
    rw [adjoin.finrank hint]
    exact (natDegree_le_natDegree (minpoly.min K z hm he)).trans (natDegree_X_pow_sub_C y).le
  have hn : finrank K K⟮z⟯ ≠ 1 := by
    intro h
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp (finrank_adjoin_simple_eq_one_iff.mp h)
    exact escape hz hs (hw ▸ w.property)
  have h₀ : 0 < finrank K K⟮z⟯ := Module.finrank_pos
  omega

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution

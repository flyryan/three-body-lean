module

public import ThreeBody.SpaceRarityPairSquare
public import Mathlib.Tactic.Ring

/-! # Degrees of the square root and a rational affine change -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open IntermediateField Module

variable {K : IntermediateField ℚ ℝ} {z x : ℝ} {y : K} {σ : K →ₐ[ℚ] ℝ}

lemma shift_simple (x : ℝ) : ℚ⟮1-2*x⟯ = ℚ⟮x⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact sub_mem (one_mem _) (mul_mem (by exact_mod_cast (IntermediateField.natCast_mem ℚ⟮x⟯ 2))
      (mem_adjoin_simple_self ℚ x))
  · have h := mem_adjoin_simple_self ℚ (1-2*x)
    have hv : (1-(1-2*x))/2=x := by ring
    have hw : (1-(1-2*x))/2 ∈ ℚ⟮1-2*x⟯ := div_mem (sub_mem (one_mem _) h)
      (by exact_mod_cast (IntermediateField.natCast_mem ℚ⟮1-2*x⟯ 2))
    rwa [hv] at hw

theorem tower_degree [FiniteDimensional ℚ K] (hp : Nat.Prime (finrank ℚ K))
    (hz : (y:ℝ)=z^2) (hs : σ y < 0) :
    K ≤ ℚ⟮z⟯ ∧ finrank ℚ ℚ⟮z⟯ = finrank ℚ K * 2 := by
  have h : K ≤ ℚ⟮z⟯ := by
    rw [←generates hp hz hs]
    exact adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ z) 2)
  have he : (K⟮z⟯).restrictScalars ℚ = ℚ⟮z⟯ :=
    (restrictScalars_adjoin_eq_sup ℚ K {z}).trans (sup_eq_right.mpr h)
  refine ⟨h, ?_⟩
  rw [←he]
  exact (finrank_mul_finrank ℚ K K⟮z⟯).symm.trans
    (congrArg (finrank ℚ K * ·) (doubles hz hs))

lemma from_rank {n : ℕ} (hn : 0<n) (h : finrank ℚ ℚ⟮x⟯=n) :
    IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree=n := by
  have : FiniteDimensional ℚ ℚ⟮x⟯ := finite_of_finrank_pos (hn.trans_eq h.symm)
  have hx : IsAlgebraic ℚ x := (IsAlgebraic.of_finite ℚ
    (AdjoinSimple.gen ℚ x)).algHom ℚ⟮x⟯.val
  exact ⟨hx, (adjoin.finrank hx.isIntegral).symm.trans h⟩

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution

module

public import ThreeBody.SpaceRarityPairDegree
public import ThreeBody.SpaceRarityPairChain

/-! # All subfields of the critical mass split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open IntermediateField Module

variable {q x : ℝ}

lemma reciprocal (q : ℝ) : ℚ⟮11/q⟯=ℚ⟮q⟯ := by
  have hn (K : IntermediateField ℚ ℝ) : (11:ℝ) ∈ K := by
    exact_mod_cast (IntermediateField.natCast_mem K 11)
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact div_mem (hn _) (mem_adjoin_simple_self ℚ q)
  · have he := div_mem (hn _) (mem_adjoin_simple_self ℚ (11/q))
    rwa [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (by norm_num : (11:ℝ)≠0)] at he

lemma base_rank (h : Optimal q x) : finrank ℚ ℚ⟮q⟯=401 := by
  obtain ⟨ha,hd⟩ := scale_root h
  rw [←reciprocal q]
  exact (adjoin.finrank ha.isIntegral).trans hd

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem arrangement (h : Optimal q x) : Tower ℚ⟮q⟯ ℚ⟮x⟯ := by
  have hs := split_geometry h
  have hr := base_rank h
  rw [←reciprocal q] at hr ⊢
  refine ⟨hs.2.1, by rw [hr]; decide, by rw [hr,hs.2.2], ?_⟩
  obtain ⟨r,hw,he⟩ := root
  rw [identified hw he h]
  obtain ⟨σ,hsign⟩ := opposite he
  have hy : 1-2*x ∈ ℚ⟮x⟯ := adjoin_simple_le_iff.mp (shift_simple x).le
  exact ⟨1-2*x,hy,deltaSq (AdjoinSimple.gen ℚ r),σ,imbalance hw he h,hsign⟩

/-- Exactly two nontrivial fields occur. -/
theorem subfields (h : Optimal q x) {F : IntermediateField ℚ ℝ} (hF : F ≤ ℚ⟮x⟯) :
    F=⊥ ∨ F=ℚ⟮q⟯ ∨ F=ℚ⟮x⟯ :=
  (arrangement h).chain hF

theorem base_irrational (h : Optimal q x) : q ∉ (⊥ : IntermediateField ℚ ℝ) := by
  intro hx
  have he := finrank_adjoin_simple_eq_one_iff.mpr hx
  rw [base_rank h] at he
  contradiction

theorem outside (h : Optimal q x) : x ∉ ℚ⟮q⟯ := by
  intro hx
  have he := le_antisymm (adjoin_simple_le_iff.mpr hx) (arrangement h).base
  have hi := (split_geometry h).2.2
  rw [he,base_rank h] at hi
  contradiction

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution

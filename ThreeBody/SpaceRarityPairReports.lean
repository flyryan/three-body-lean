module

public import ThreeBody.SpaceRarityPairRatios

/-! # All degrees of rational linear comparisons -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open IntermediateField Module

/-- The entire field seen by a reading, together with its degree over the rationals. -/
structure Reads (y : ℝ) (K : IntermediateField ℚ ℝ) (n : ℕ) : Prop where
  field : ℚ⟮y⟯=K
  algebraic : IsAlgebraic ℚ y
  degree : (minpoly ℚ y).natDegree=n

variable {q x u : ℝ}

lemma reads_of_eq {K : IntermediateField ℚ ℝ} {n : ℕ} (he : ℚ⟮u⟯=K)
    (hn : finrank ℚ K=n) (hp : 0<n) : Reads u K n := by
  obtain ⟨a,b⟩ := from_rank hp (by rwa [he])
  exact ⟨he,a,b⟩

lemma Reads.reciprocal {K : IntermediateField ℚ ℝ} {n : ℕ} (h : Reads u K n) :
    Reads u⁻¹ K n := by
  have he : ℚ⟮u⁻¹⟯ = ℚ⟮u⟯ := by
    apply le_antisymm <;> rw [adjoin_simple_le_iff]
    · exact inv_mem (mem_adjoin_simple_self ℚ u)
    · simpa only [inv_inv] using inv_mem (mem_adjoin_simple_self ℚ u⁻¹)
  refine reads_of_eq (he.trans h.field) ?_ ?_
  · rw [←h.field,adjoin.finrank h.algebraic.isIntegral,h.degree]
  rw [←h.degree]
  exact minpoly.natDegree_pos h.algebraic.isIntegral

namespace Mix
variable {m n : Mix}

theorem classification (h : Optimal q x) (hn : n.nonzero) :
    let y := m.eval q x / n.eval q x
    (m.proportional n ∧ Reads y ⊥ 1) ∨
    (¬m.proportional n ∧ m.symmetric ∧ n.symmetric ∧ Reads y ℚ⟮q⟯ 401) ∨
    (¬m.proportional n ∧ ¬(m.symmetric ∧ n.symmetric) ∧ Reads y ℚ⟮x⟯ 802) := by
  by_cases hm : m.proportional n
  · exact Or.inl ⟨hm, reads_of_eq (le_bot_iff.mp
      (adjoin_simple_le_iff.mpr ((ratio_rat h hn).mpr hm))) IntermediateField.finrank_bot
        (by decide)⟩
  by_cases hb : m.symmetric ∧ n.symmetric
  · exact Or.inr (Or.inl ⟨hm,hb.1,hb.2,
      reads_of_eq (base_case h hn hm hb) (base_rank h) (by decide)⟩)
  exact Or.inr (Or.inr ⟨hm,hb,
    reads_of_eq (full_case h hn hm hb) (split_geometry h).2.2 (by decide)⟩)

theorem full (h : Optimal q x) (m n : Mix) (hn : n.nonzero)
    (hm : ¬m.proportional n) (hb : ¬(m.symmetric ∧ n.symmetric)) :
    Reads (m.eval q x / n.eval q x) ℚ⟮x⟯ 802 :=
  reads_of_eq (full_case h hn hm hb) (split_geometry h).2.2 (by decide)

end Mix
end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution

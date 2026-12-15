module

public import ThreeBody.SpatialTubeIntervals

/-! # How many intervals are separate, and when do they join up? -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
variable (H : Curve φ) {N K : ℕ}

lemma cover (ρ : ℝ) (N : ℕ) : tube H ρ ⊆ head H ρ N ∪ tail H ρ N := by
  intro k hk
  obtain ⟨x,hx,he⟩ := H.nearest k
  have h : |k-x| ≤ ρ := he ▸ (show H.margin k ≤ ρ from hk)
  rcases hx with rfl|⟨m,rfl⟩
  · rw [abs_le] at h
    have hm := H.above N
    exact Or.inr ⟨by linarith,by linarith⟩
  rcases lt_or_ge m N with hN|hN
  · exact Or.inl ((head_iff H).mpr ⟨m,hN,h⟩)
  rw [abs_le] at h
  have hm := H.above m
  have hn := H.ordered.antitone hN
  exact Or.inr ⟨by linarith,by linarith⟩

/-- Once consecutive neighborhoods overlap, they leave no holes down to the limit. -/
lemma covered (hK : ∀ i ≥ K, Spacing.width H i ≤ 2*ρ) : tail H ρ K ⊆ tube H ρ := by
  rintro k ⟨ha,hb⟩
  change H.margin k ≤ ρ
  rcases le_or_gt k H.tuned with h|h
  · rw [H.below h]
    linarith
  rcases le_or_gt (H.contact K) k with h'|h'
  · refine (H.margin_pass k K).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith
  obtain ⟨i,hl,hu⟩ := H.bracket h (h'.trans_le (H.ordered.antitone (Nat.zero_le K)))
  have hi : K ≤ i := by
    by_contra! hi
    exact h'.not_ge ((H.ordered.antitone (Nat.succ_le_of_lt hi)).trans hl.le)
  have hm := hK i hi
  unfold Spacing.width at hm
  rw [H.between hl.le hu]
  by_cases hk : k-H.contact (i+1) ≤ ρ
  · exact (min_le_left _ _).trans hk
  exact (min_le_right _ _).trans (by linarith)

lemma separate (hN : ∀ i < N, 2*ρ < Spacing.width H i) (h : N ≤ K)
    (hk : k ∈ head H ρ N) : H.contact K+ρ < k := by
  obtain ⟨i,hi,hu⟩ := (head_iff H).mp hk
  have hm := H.ordered.antitone ((Nat.succ_le_of_lt hi).trans h)
  have hw := hN i hi
  rw [abs_le] at hu
  unfold Spacing.width at hw
  linarith

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space

module

public import ThreeBody.RadialSeriesDecrease

/-! # Time comparisons on finite segments including binary contacts -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {W K : ℝ → ℝ} {good : ℝ → Prop}
  (H : Approach T e good I W K)
include H

theorem lower_finite (he : 0 ≤ e) (hp : 0 < k)
    (ha : 0 ≤ a) (hb : b ≤ T) (hab : a ≤ b)
    (hr : ∀ t ∈ Ioo a b, good t → effective e (I t) (W t+e*t) ≤ k)
    (n : ℕ) :
    a + lower n e k (I a) ≤ b + lower n e k (I b) := by
  have hc : ContinuousOn (fun t => t + lower n e k (I t)) (Icc 0 T) :=
    continuousOn_id.add ((lower_cont he hp n).comp_continuousOn H.size)
  apply H.pieces.compare ha hb hab (hc.mono (Icc_subset_Icc ha hb))
  intro t ht hg
  have hu : t ∈ Ioo 0 T := ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩
  have hi := H.positive t (Ioo_subset_Ico_self hu)
  have hd : HasDerivAt I (2*((W t + e*t)*1)) t := by
    rw [mul_one]
    exact H.size_deriv t hu hg
  exact lower_rate he hp hi hd (hasDerivAt_id' t) zero_le_one
    (lower_test he hp hi (hr _ ht hg)) n

theorem upper_finite (he : 0 ≤ e) (hp : 0 < k)
    (ha : 0 ≤ a) (hb : b ≤ T) (hab : a ≤ b)
    (hr : ∀ t ∈ Ioo a b, good t → k ≤ effective e (I t) (W t+e*t))
    (n : ℕ) :
    b + upper n e k (I b) ≤ a + upper n e k (I a) := by
  have hc : ContinuousOn (fun t => -(t + upper n e k (I t))) (Icc 0 T) :=
    (continuousOn_id.add ((upper_cont he hp n).comp_continuousOn H.size)).neg
  apply neg_le_neg_iff.mp
  apply H.pieces.compare ha hb hab (hc.mono (Icc_subset_Icc ha hb))
  intro t ht hg
  have hu : t ∈ Ioo 0 T := ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩
  have hi := H.positive t (Ioo_subset_Ico_self hu)
  have hd : HasDerivAt I (2*((W t + e*t)*1)) t := by
    rw [mul_one]
    exact H.size_deriv t hu hg
  exact upper_rate he hp hi hd (hasDerivAt_id' t) zero_le_one
    (upper_test he hp hi (H.shrinking he (Ioo_subset_Ico_self hu)).le (hr _ ht hg)) n

end ThreeBody.Sundman.RadialSeries

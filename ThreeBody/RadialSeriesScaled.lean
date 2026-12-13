module

public import ThreeBody.RadialSeriesFastest

/-! # A strict comparison when the initial inward rate exceeds the minimum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {W K : ℝ → ℝ} {good : ℝ → Prop}
  (H : Approach T e good I W K)
include H

/-- If the inward speed exceeds the comparison speed throughout an
interval, we can increase the rate of the upper clock on that interval. -/
theorem scaled_upper (he : 0 ≤ e) (hp : 0 < k) (hc : 0 < s)
    (ha : 0 ≤ a) (hb : b < T) (hab : a ≤ b)
    (hr : ∀ t ∈ Ioo a b, W t+e*t+s*weight e k √(I t) ≤ 0) :
    s*b + radialTime e k (I b) ≤ s*a + radialTime e k (I a) := by
  have h₁ := H.positive a ⟨ha,hab.trans_lt hb⟩
  have h₂ := H.positive b ⟨ha.trans hab,hb⟩
  apply le_of_tendsto_of_tendsto'
    ((upper_tendsto he hp h₂).const_add (s*b))
    ((upper_tendsto he hp h₁).const_add (s*a))
  intro n
  have cc : ContinuousOn (fun t => -(s*t + upper n e k (I t))) (Icc 0 T) :=
    ((continuousOn_const.mul continuousOn_id).add
      ((upper_cont he hp n).comp_continuousOn H.size)).neg
  apply neg_le_neg_iff.mp
  apply H.pieces.compare ha hb.le hab (cc.mono (Icc_subset_Icc ha hb.le))
  intro t ht hg
  have hu : t ∈ Ioo 0 T := ⟨ha.trans_lt ht.1,ht.2.trans hb⟩
  have hi := H.positive t (Ioo_subset_Ico_self hu)
  have hd : HasDerivAt I (2*((W t + e*t)/s*s)) t := by
    rw [div_mul_cancel₀ _ hc.ne']
    exact H.size_deriv t hu hg
  have hu' : HasDerivAt (fun t => s*t) s t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul s
  apply upper_rate he hp hi hd hu' hc.le _ n
  apply (div_le_iff₀ hc).mpr
  linarith only [hr t ht]

lemma speed_gap (he : 0 ≤ e) (hp : 0 < k) (ha : a ∈ Ico 0 T)
    (h : k < effective e (I a) (W a+e*a)) :
    ∃ s > 1, W a+e*a+s*weight e k √(I a) < 0 := by
  have hi := H.positive _ ha
  have hn := H.shrinking he ha
  have hw := weight_pos he hp (sqrt_pos.mpr hi)
  have hlt : weight e k √(I a) < -(W a+e*a) := by
    rw [←sq_lt_sq₀ hw.le (neg_pos.mpr hn).le,weight_sq he hp (sqrt_nonneg _),
      sq_sqrt hi.le,neg_sq]
    by_contra! h'
    exact h.not_ge ((effective_le hi).mpr h')
  have h₁ : 1 < -(W a+e*a)/weight e k √(I a) := (one_lt_div hw).mpr hlt
  obtain ⟨s,hs,hs'⟩ := exists_between h₁
  exact ⟨s,hs,by linarith only [(lt_div_iff₀ hw).mp hs']⟩

end ThreeBody.Sundman.RadialSeries

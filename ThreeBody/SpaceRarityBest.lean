module

public import ThreeBody.SpaceRarityEdgesWide

/-! # Attainment of a sharp uniform mass bound -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Set Filter Turning

namespace Arc
variable {k s : ℝ}

lemma summit_range (hk : 1<k) (hs : 11/14≤summit k) :
    k∈Icc (2:ℝ) 2000000 := by
  have hr := summit_pos hk
  obtain ⟨t,h⟩ := (peak hk).mem
  constructor
  · by_contra! hn
    linarith only [small_split hk hn.le hr h,hs]
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hs 2)
    (zero_lt_one.trans hk).le
  linarith only [hp,parameter_bound hk hr h]

theorem summit_zero : Tendsto summit atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [eventually_gt_atTop (1:ℝ)] with k hk
    exact hb.trans (summit_pos hk)
  intro b hb
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop (1000000/b^2)] with k hk ht
  obtain ⟨t,h⟩ := (peak hk).mem
  have hc := parameter_bound hk (summit_pos hk) h
  have hl := (div_le_iff₀ (pow_pos hb 2)).mp ht
  by_contra! hu
  exact hc.not_ge (hl.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hb.le hu 2) (zero_lt_one.trans hk).le))

structure Best (k : ℝ) : Prop where
  curve : 1<k
  maximal : ∀ j, 1<j → summit j≤summit k

lemma Best.reserve (h : Best k) : 11/14≤summit k :=
  ((feasible_iff (by norm_num) (by norm_num)).mp peak_trial).trans (h.maximal _ (by norm_num))

lemma Best.range (h : Best k) : k∈Icc (2:ℝ) 2000000 := summit_range h.curve h.reserve

theorem best : ∃ k, Best k := by
  have hc : ContinuousOn summit (Icc (2:ℝ) 2000000) := by
    intro k hk
    exact (summit_cont (by linarith only [hk.1])).continuousWithinAt
  have ht : (100:ℝ)∈Icc (2:ℝ) 2000000 := by constructor <;> norm_num
  obtain ⟨k,hk,hu⟩ := isCompact_Icc.exists_isMaxOn ⟨100,ht⟩ hc
  have hx : 11/14≤summit k :=
    ((feasible_iff (by norm_num) (by norm_num)).mp peak_trial).trans (hu ht)
  refine ⟨k,by linarith only [hk.1],?_⟩
  intro j hj
  rcases le_total (summit j) (11/14) with hl|hl
  · exact hl.trans hx
  exact hu (summit_range hj hl)

end Arc

theorem onset_unbounded : Tendsto onset atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  have hc := (tendsto_const_nhds (x:=b)).mul Arc.summit_zero
  filter_upwards [eventually_gt_atTop (1:ℝ),hc.eventually (gt_mem_nhds
    (show b*0<(11:ℝ) by simp))] with k hk ht
  exact (le_div_iff₀ (Arc.summit_pos hk)).mpr (le_of_lt ht)

lemma Arc.Best.le {k j : ℝ} (h : Arc.Best k) (hj : 1<j) : onset k≤onset j :=
  div_le_div_of_nonneg_left (by norm_num) (Arc.summit_pos hj) (h.maximal _ hj)

lemma Arc.Best.bounds {k : ℝ} (h : Arc.Best k) : 11<onset k ∧ onset k≤14 :=
  ⟨onset_bound h.curve,(div_le_iff₀ (Arc.summit_pos h.curve)).mpr (by linarith only [h.reserve])⟩

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution

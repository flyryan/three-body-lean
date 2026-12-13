module

public import ThreeBody.RadialSeriesScaled

/-! # Exactly when a collapse attains the latest radial clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {W K : ℝ → ℝ} {good : ℝ → Prop}
  (H : Approach T e good I W K)
include H

lemma faster_interval (he : 0 ≤ e) (hp : 0 < k) (ha : a ∈ Ico 0 T)
    (h : k < effective e (I a) (W a+e*a)) :
    ∃ s > 1, ∃ b ∈ Ioo a T, ∀ t ∈ Ioo a b,
      W t+e*t+s*weight e k √(I t) ≤ 0 := by
  obtain ⟨s,hs,h₀⟩ := speed_gap H he hp ha h
  let f := fun t => W t+e*t+s*weight e k √(I t)
  have ci := H.size.mono Ico_subset_Icc_self
  have hf : ContinuousOn f (Ico 0 T) :=
    (H.rate.add (continuousOn_const.mul continuousOn_id)).add (continuousOn_const.mul
      (ci.sqrt.sqrt.mul (continuousOn_const.mul
        ((continuousOn_const.mul ci.sqrt).add continuousOn_const)).sqrt))
  have hu : {t | f t < 0} ∈ 𝓝[Ico 0 T] a := (hf a ha) (gt_mem_nhds h₀)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hu
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min ha.2 (lt_add_of_pos_right a hδ))
  refine ⟨s,hs,b,⟨hb,hb'.trans_le (min_le_left _ _)⟩,fun t ht => ?_⟩
  have hh : t < a+δ := ht.2.trans (hb'.trans_le (min_le_right _ _))
  have ht' : t ∈ Metric.ball a δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
    linarith only [hh]
  exact le_of_lt (hδ' ⟨ht',ha.1.trans ht.1.le,ht.2.trans
    (hb'.trans_le (min_le_left _ _))⟩)

theorem latest_iff (he : 0 ≤ e) (hp : 0 < k)
    (hk : ∀ t ∈ Ioo 0 T, good t → k ≤ (K t/2-e) * √(I t))
    (hv : ∀ t ∈ Ioo 0 T, good t → (W t+e*t)^2 ≤ I t * K t)
    (ha : a ∈ Ico 0 T) :
    T-a = radialTime e k (I a) ↔ effective e (I a) (W a+e*a) = k := by
  refine ⟨fun hx => ?_,exact_time H he hp hk hv ha⟩
  apply le_antisymm _ (minimum_le H he hk ha)
  by_contra! h
  obtain ⟨s,hs,b,hb,hp'⟩ := faster_interval H he hp ha h
  have hu := scaled_upper H he hp (zero_lt_one.trans hs) ha.1 hb.2 hb.1.le hp'
  have hw := (window H he hp hk hv (show b ∈ Ico 0 T from ⟨ha.1.trans hb.1.le,hb.2⟩)).2
  linarith only [hx,hu,hw,mul_pos (sub_pos.mpr hs) (sub_pos.mpr hb.1)]

end ThreeBody.Sundman.RadialSeries

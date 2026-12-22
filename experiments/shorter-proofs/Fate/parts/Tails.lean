/-!
## A comparison of second derivatives at infinity

The first derivative of inertia is continuous even at a binary.
In the curvature test it is enough to know the second derivative
immediately to the right of every sufficiently late date.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tail

abbrev Scalar := ℝ → ℝ

variable {f v : Scalar} {a b : ℝ}

/-- A fresh strictly increasing right interval at each point rules out
a maximum before the right endpoint. -/
lemma rising_right (h : ∀ᶠ t in atTop, ContinuousAt f t ∧
    ∀ᶠ u in 𝓝[>] t, ∃ w > 0, HasDerivAt f w u) :
    ∀ᶠ t in atTop, ∀ u ≥ t, f t ≤ f u := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop T] with t ht
  intro u hu
  have hc : ContinuousOn f (Icc t u) := fun x hx =>
    (hT x (ht.trans hx.1)).1.continuousWithinAt
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMaxOn ⟨t,left_mem_Icc.mpr hu⟩ hc
  suffices x = u by subst x; exact m (left_mem_Icc.mpr hu)
  by_contra ne
  obtain ⟨z,hz,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hT x (ht.trans hx.1)).2.and ((gt_mem_nhds (hx.2.lt_of_ne ne)).filter_mono nhdsWithin_le_nhds))
  obtain ⟨y,hy,hyz⟩ := exists_between (show x < z from hz)
  have yu : y < u := (hd ⟨hy,hyz⟩).2
  have hm : StrictMonoOn f (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc hx.1 yu.le))
    rw [interior_Icc]
    intro s hs
    obtain ⟨w,hw,hf⟩ := (hd (show s ∈ Ioo x z from ⟨hs.1,hs.2.trans hyz⟩)).1
    rwa [hf.deriv]
  exact (hm (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy).not_ge
    (m (show y ∈ Icc t u from ⟨hx.1.trans hy.le,yu.le⟩))

lemma rising (h : ∀ᶠ t in atTop, ∃ w > 0, HasDerivAt f w t) :
    ∀ᶠ t in atTop, ∀ u ≥ t, f t ≤ f u := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  apply rising_right
  filter_upwards [eventually_gt_atTop T] with t ht
  obtain ⟨_,_,hf⟩ := hT t ht.le
  refine ⟨hf.continuousAt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hT s (ht.trans (show t < s from hs)).le

lemma lower (h : ∀ᶠ t in atTop, ∃ w > a, HasDerivAt f w t) :
    ∃ c, ∀ᶠ t in atTop, a*t+c ≤ f t := by
  have m : ∀ᶠ t in atTop, ∀ u ≥ t, f t-a*t ≤ f u-a*u := by
    apply rising (f := fun t => f t-a*t)
    filter_upwards [h] with t ht
    obtain ⟨w,hw,hf⟩ := ht
    exact ⟨_,sub_pos.mpr hw,by simpa using hf.fun_sub ((hasDerivAt_id' t).const_mul a)⟩
  obtain ⟨t,ht⟩ := m.exists
  refine ⟨f t-a*t,?_⟩
  filter_upwards [eventually_ge_atTop t] with u hu
  linarith only [ht u hu]

lemma divide_lower (h : ∀ᶠ t in atTop, ∃ w > b, HasDerivAt f w t) (hab : a < b) :
    ∀ᶠ t in atTop, a < f t/t := by
  obtain ⟨c,hc⟩ := lower h
  have lim : Tendsto (fun t => b+c/t) atTop (𝓝 b) := by
    simpa using ((show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_div_atTop c).const_add b
  filter_upwards [hc,lim.eventually (lt_mem_nhds hab),eventually_gt_atTop 0] with t ht w hp
  exact w.trans_le (by field_simp; linarith)

lemma slope (hd : ∀ᶠ t in atTop, HasDerivAt f (v t) t)
    (hv : Tendsto v atTop (𝓝 a)) :
    Tendsto (fun t => f t/t) atTop (𝓝 a) := by
  have low {g p : Scalar} {x y : ℝ} (d : ∀ᶠ t in atTop, HasDerivAt g (p t) t)
      (l : Tendsto p atTop (𝓝 x)) (hy : y < x) : ∀ᶠ t in atTop, y < g t/t := by
    obtain ⟨k,hk,hx⟩ := exists_between hy
    exact divide_lower ((d.and (l.eventually (lt_mem_nhds hx))).mono
      fun _ h => ⟨_,h.2,h.1⟩) hk
  refine tendsto_order.mpr ⟨fun _ => low hd hv,fun b hb => ?_⟩
  simpa only [neg_div,neg_lt_neg_iff] using
    (low (g := fun t => -f t) (p := fun t => -v t) (hd.mono fun _ d => d.neg)
      hv.neg (neg_lt_neg hb))

/-- An eventually bounded above function cannot have second derivative
strictly greater than a positive multiple of 1/t off isolated dates. -/
theorem curvature (ha : 0 < a) (bound : ∀ᶠ t in atTop, f t ≤ b)
    (h : ∀ᶠ t in atTop, HasDerivAt f (v t) t ∧ ContinuousAt v t ∧
       ∀ᶠ s in 𝓝[>] t, ∃ w, a/s < w ∧ HasDerivAt v w s) : False := by
  have grow : ∀ᶠ t in atTop, ∀ u ≥ t, v t - a*Real.log t ≤ v u - a*Real.log u := by
    apply rising_right (f := fun x => v x - a*Real.log x)
    filter_upwards [h,eventually_gt_atTop 0] with t ht hp
    refine ⟨ht.2.1.sub (continuousAt_const.mul (Real.continuousAt_log hp.ne')),?_⟩
    filter_upwards [ht.2.2,self_mem_nhdsWithin] with s hs hts
    obtain ⟨w,hw,d⟩ := hs
    refine ⟨w-a/s,sub_pos.mpr hw,?_⟩
    simpa only [div_eq_mul_inv] using d.fun_sub
      ((Real.hasDerivAt_log (hp.trans (show t < s from hts)).ne').const_mul a)
  obtain ⟨t,ht⟩ := grow.exists
  have high : ∀ᶠ u in atTop, ∃ w > 1, HasDerivAt f w u := by
    have step := Real.tendsto_log_atTop.eventually
      (eventually_gt_atTop ((1-(v t - a*Real.log t))/a))
    filter_upwards [eventually_ge_atTop t,step,h] with u hu w hh
    exact ⟨_,by linarith only [ht _ hu,(div_lt_iff₀ ha).mp w],hh.1⟩
  obtain ⟨c,hc⟩ := lower high
  obtain ⟨s,⟨hs,hb⟩,hw⟩ := ((hc.and bound).and (eventually_gt_atTop (b-c))).exists
  linarith

end ThreeBody.Space.Tail
end
end

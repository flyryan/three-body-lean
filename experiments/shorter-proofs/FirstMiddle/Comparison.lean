module

public import FirstMiddle.Line

/-! # The comparison at the endpoint

The last two shorter sides cannot tie in the equal-mass case. The pair
continues turning, whereas a midpoint on the line would force its turn
to vanish. In the unequal case a strict inequality persists under perturbations.
-/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

lemma Drop.impulse_increases (H : Drop M T q v) (hg : ∀ u ∈ Ioo 0 T, 0 < gap (q u)) :
    StrictMonoOn (fun u => impulse M (q u) (v u)) (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) H.pair_cont.2
  rw [interior_Icc]
  intro u hu
  rw [(H.segment.equations hu).2.deriv]
  have hq := H.rank u (Ioo_subset_Icc_self hu)
  obtain ⟨ha,_,hc⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have hw : ‖(q u).2.2-(q u).1‖ < ‖(q u).2.1-(q u).1‖ :=
    lt_of_pow_lt_pow_left₀ 2 ha.le (sub_pos.mp (hg u hu))
  have hn := (inv_lt_inv₀ (pow_pos ha 3) (pow_pos hc 3)).mpr (pow_lt_pow_left₀ hw hc.le (by decide))
  exact mul_pos (mul_pos (div_pos (mul_pos M.grav M.h₁) (add_pos M.h₂ M.h₃))
    (sub_pos.mpr hn)) (sqrt_pos.mpr (positive M hq))

lemma Drop.turned (H : Drop M T q v) (hg : ∀ u ∈ Ioo 0 T, 0 < gap (q u))
    (ht : t ∈ Ioc 0 T) : 0 < impulse M (q t) (v t) := by
  have hh := H.impulse_increases hg (left_mem_Icc.mpr H.time.le) (Ioc_subset_Icc_self ht) ht.1
  simpa only [H.rest,impulse_zero] using hh

theorem FirstLine.still (H : FirstLine M T q v) :
    Still (mass M) (x (q T)) (y M (q T)) (x (v T)) (y M (v T)) := by
  intro u w
  let F (t : ℝ) := mass M*(⟪x (q t),u⟫*⟪x (v t),w⟫-⟪x (v t),u⟫*⟪x (q t),w⟫)+
    ⟪y M (q t),u⟫*⟪y M (v t),w⟫-⟪y M (v t),u⟫*⟪y M (q t),w⟫
  have hq := (H.speed T (right_mem_Icc.mpr H.time.le)).continuousAt
  have hv := (H.newton T (right_mem_Icc.mpr H.time.le)).continuousAt
  have hf : ContinuousAt F T := by unfold F y x rightGap;fun_prop
  have hh : ∀ᶠ t in 𝓝[<] T, F t = 0 := by
    filter_upwards [Ioo_mem_nhdsLT H.time] with t ht
    exact weighted ((H.earlier ht).no_spin (right_mem_Icc.mpr ht.1.le)) u w
  exact tendsto_nhds_unique_of_eventuallyEq (hf.continuousWithinAt (s := Iio T))
    tendsto_const_nhds hh

theorem FirstLine.rotating (H : FirstLine M T q v) (hg : ∀ t ∈ Ioo 0 T, 0 < gap (q t)) :
    0 < area2 (x (q T)) (x (v T)) := by
  have hr : T/2 ∈ Ioo 0 T := ⟨half_pos H.time,half_lt_self H.time⟩
  have hj := (H.earlier hr).turned
    (fun _ hu => hg _ ⟨hu.1,hu.2.trans hr.2⟩) (right_mem_Ioc.mpr hr.1)
  have hq := (H.speed T (right_mem_Icc.mpr H.time.le)).continuousAt
  have hv := (H.newton T (right_mem_Icc.mpr H.time.le)).continuousAt
  have hf : ContinuousAt (fun t => area2 (x (q t)) (x (v t))) T := by
    unfold area2 x rightGap;fun_prop
  apply lt_of_lt_of_le (sq_pos_of_pos hj)
  apply ge_of_tendsto (hf.continuousWithinAt (s := Iio T))
  filter_upwards [Ioo_mem_nhdsLT hr.2] with t ht
  have ht' := hr.1.trans ht.1
  have G := H.earlier ⟨ht',ht.2⟩
  have hu := right_mem_Icc.mpr ht'.le
  have hp := G.impulse_increases (fun _ hs => hg _ ⟨hs.1,hs.2.trans ht.2⟩)
    (show T/2 ∈ Icc 0 t from ⟨hr.1.le,ht.1.le⟩) hu ht.1
  have hw := impulse_sq (G.rank t hu) (G.no_spin hu)
  unfold area2
  rw [real_inner_comm (x (v t)) (x (q t))]
  linarith only [hw,pow_le_pow_left₀ hj.le hp.le 2]

theorem FirstLine.off_center (H : FirstLine M T q v) (hg : ∀ t ∈ Ioo 0 T, 0 < gap (q t)) :
    y M (q T) ≠ 0 := by
  intro hy
  have hs := H.still (x (q T)) (x (v T))
  rw [hy,inner_zero_left,inner_zero_left,mul_zero,zero_mul,add_zero,sub_zero,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm (x (q T)) (x (v T)),← sq] at hs
  exact (mul_pos (mass_pos M) (H.rotating hg)).ne' hs

theorem FirstLine.projection_end (H : FirstLine M T q v)
    (hm : M.m₂ ≤ M.m₃) (hp : 0 < ⟪x (q 0),y M (q 0)⟫) :
    0 < ⟪x (q T),y M (q T)⟫ := by
  have hf : 0 < offset M (q 0) :=
    div_pos hp (sqrt_pos.mpr (positive M (H.rank 0 (left_mem_Ico.mpr H.time))))
  have hi (u : ℝ) (hu : u ∈ Ioo 0 T) : 0 < ⟪x (q u),y M (q u)⟫ :=
    by
      have hh := hf.trans_le ((H.earlier hu).outward hm hf (right_mem_Icc.mpr hu.1.le))
      rwa [offset,shear,lt_div_iff₀ (sqrt_pos.mpr (positive M (H.rank u (Ioo_subset_Ico_self hu)))),zero_mul] at hh
  have hg (u : ℝ) (hu : u ∈ Ioo 0 T) : 0 < gap (q u) := by
    have hh := closer hm (hi u hu)
    exact sub_pos.mpr (pow_lt_pow_left₀ hh (norm_nonneg _) (by decide : 2 ≠ 0))
  have hq := (H.speed T (right_mem_Icc.mpr H.time.le)).continuousAt
  have ht : ContinuousAt (fun t => ⟪x (q t),y M (q t)⟫) T := by
    unfold y x rightGap;fun_prop
  have hw : 0 ≤ ⟪x (q T),y M (q T)⟫ := ge_of_tendsto (ht.continuousWithinAt (s := Iio T))
    (eventually_of_mem (Ioo_mem_nhdsLT H.time) fun u hu => (hi u hu).le)
  apply hw.lt_of_ne
  intro hz
  have ha := area_scaling M (q T)
  have he : area2 (leftGap (q T)) (rightGap (q T)) = 0 := H.finish
  rw [he,mul_zero,area2,← hz,zero_pow (by decide : 2 ≠ 0),sub_zero] at ha
  have hx : 0 < ‖x (q T)‖ := (H.ordinary T (right_mem_Icc.mpr H.time.le)).2.1
  exact (mul_pos (sq_pos_of_pos hx)
    (sq_pos_of_pos (norm_pos_iff.mpr (H.off_center hg)))).ne' ha

theorem FirstLine.positive_end (H : FirstLine M T q v)
    (hm : M.m₂ ≤ M.m₃)
    (hp : (M.m₃-M.m₂)*d23 (q 0) < (M.m₂+M.m₃)*gap (q 0)) : 0 < gap (q T) := by
  have hh : 0 < ⟪x (q 0),y M (q 0)⟫ := by
    unfold gap at hp
    linarith only [projection M (q 0),hp]
  have he := closer hm (H.projection_end hm hh)
  exact sub_pos.mpr (pow_lt_pow_left₀ he (norm_nonneg _) (by decide : 2 ≠ 0))

theorem FirstLine.equal_end (H : FirstLine M T q v)
    (hm : M.m₂ = M.m₃) (hp : 0 < gap (q 0)) : 0 < gap (q T) :=
  H.positive_end hm.le (by rw [hm,sub_self,zero_mul]; exact mul_pos (add_pos M.h₃ M.h₃) hp)

theorem FirstLine.product_end (H : FirstLine M T q v)
    (hm : M.m₂ = M.m₃) (hp : gap (q 0) ≠ 0) : 0 < gap (q 0)*gap (q T) := by
  rcases hp.lt_or_gt with h|h
  · have he (X : Bodies E) : gap (Relabel.flip X) = -gap X := by
      simp [gap,d12,d13,Relabel.flip]
    have hi := H.reverse.equal_end (show (Relabel.reverse M).m₂ =
      (Relabel.reverse M).m₃ from hm.symm) (by rw [he];exact neg_pos.mpr h)
    rw [he] at hi
    exact mul_pos_of_neg_of_neg h (neg_pos.mp hi)
  exact mul_pos h (H.equal_end hm h)

theorem FirstLine.order_end (H : FirstLine M T q v) (he : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (h : scalene (q 0)) : SameOrder (q 0) (q T) := by
  have h₀ := H.product_end he.2 (sub_ne_zero.mpr h.1)
  have h₁ := H.cycle.product_end (he.1.trans he.2).symm (sub_ne_zero.mpr (cycle_scalene h).1)
  have h₂ := H.cycle.cycle.product_end he.1
    (sub_ne_zero.mpr (cycle_scalene (cycle_scalene h)).1)
  rw [gap_cycle,gap_cycle] at h₁
  rw [gap_twice,gap_twice] at h₂
  exact ⟨h₀,h₁,h₂⟩

theorem FirstLine.order_through (H : FirstLine M T q v) (he : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (h : scalene (q 0)) (ht : t ∈ Icc 0 T) : SameOrder (q 0) (q t) := by
  rcases ht.2.eq_or_lt with hT|hT
  · rw [hT];exact H.order_end he h
  obtain ⟨s,hs,hts⟩ := exists_between hT
  exact (H.earlier ⟨ht.1.trans_lt hs,hts⟩).same_order he h ⟨ht.1,hs.le⟩

/-! ## Stability near a tall isosceles release -/

def Strict (M : Masses) (Q V : Bodies E) :=
  gap Q < 0 ∧ 0 < imbalance M Q V ∧ impulse M Q V < 0

lemma Strict.strong (h : Strict M Q V) : Strong M Q V := ⟨h.1,h.2.1.le,h.2.2⟩

lemma signs_cont (M : Masses) (hq : triangle Q) (V : Bodies E) :
    ContinuousAt (fun z : State E => imbalance M z.1 z.2) (Q,V) ∧
    ContinuousAt (fun z : State E => impulse M z.1 z.2) (Q,V) := by
  have hx : Continuous (x (E := E)) := by unfold x rightGap; fun_prop
  have hy : Continuous (y (E := E) M) := by unfold y; fun_prop
  have ha : Continuous (fun z : State E => area2 (x z.1) (y M z.1)) := by
    unfold area2; fun_prop
  have ht : Continuous (fun z : State E => turn (x z.1) (y M z.1) (x z.2)) := by
    unfold turn; fun_prop
  have hp := positive M hq
  constructor
  · have hc : ContinuousAt (fun z : State E => C M z.1 z.2) (Q,V) := by
      unfold C coeff
      simp only [swap_area (x _) (y M _)]
      exact ContinuousAt.div (by fun_prop) ha.continuousAt hp.ne'
    have hb : ContinuousAt (fun z : State E => A M z.1 z.2) (Q,V) := by
      unfold A coeff
      exact ContinuousAt.div (by fun_prop) ha.continuousAt hp.ne'
    exact (hc.sub hb).mul ha.sqrt.continuousAt
  exact ht.continuousAt.div ha.sqrt.continuousAt (sqrt_pos.mpr hp).ne'

theorem Strict.near (h : Strict M Q V) (hq : triangle Q) :
    ∀ᶠ z : State E in 𝓝 (Q,V), Strict M z.1 z.2 := by
  obtain ⟨ha,hb⟩ := signs_cont M hq V
  exact (((gap_cont.comp continuous_fst).continuousAt (x := (Q,V))).eventually
    (gt_mem_nhds h.1)).and ((ha.eventually (lt_mem_nhds h.2.1)).and (hb.eventually (gt_mem_nhds h.2.2)))

omit [InnerProductSpace ℝ E] in
lemma Guard.near (h : Guard M Q) : ∀ᶠ X in 𝓝 Q, Guard M X := by
  have ha : Continuous (fun X : Bodies E => (M.m₃-M.m₁)*d13 X) := by unfold d13;fun_prop
  have hb : Continuous (fun X : Bodies E => (M.m₁+M.m₃)*(d12 X-d23 X)) := by unfold d12 d23;fun_prop
  filter_upwards [(ha.continuousAt (x := Q)).eventually_lt hb.continuousAt h.2.2] with X hX
  exact ⟨h.1,h.2.1,hX⟩

lemma Drop.strict (H : Drop M T q v) (hg : Guard M (q 0))
    (hh : ∀ u ∈ Ioc 0 T, gap (q u) < 0) : Strict M (q T) (v T) := by
  have hw := H.moves hg.1 le_rfl le_rfl H.time
    (fun u hu => H.guarded hg (Ioo_subset_Icc_self hu))
    (fun u hu => hh u (Ioo_subset_Ioc_self hu))
  rw [H.rest,imbalance_zero,impulse_zero] at hw
  exact ⟨hh T (right_mem_Ioc.mpr H.time),hw⟩

theorem guarded_release [ProperSpace E] (hq : triangle Q) (hg : Guard M Q) (hh : gap Q < 0) :
    Lands M Q := by
  obtain ⟨t,ht,h⟩ := from_rest M hq (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨p,w,he,H,_⟩ := h.self_of_nhds
  subst Q
  have hc : Committed M (p 0) (w 0) := by
    rw [H.rest];exact ⟨hh,(imbalance_zero M _).ge,(impulse_zero M _).le⟩
  have hw := H.strict hg (fun _ hu =>
    H.no_return hg (left_mem_Icc.mpr ht.le) hc (Ioc_subset_Icc_self hu))
  exact H.terminal hg hw.strong

omit [InnerProductSpace ℝ E] in
lemma Guard.short_base (hg : Guard M Q) : d23 Q < d12 Q := by
  have h : 0 ≤ (M.m₃-M.m₁)*d13 Q := mul_nonneg (sub_nonneg.mpr hg.1) (sq_nonneg _)
  exact sub_pos.mp (pos_of_mul_pos_right (h.trans_lt hg.2.2) (add_pos M.h₁ M.h₃).le)

theorem tall_curvature (hq : triangle Q) (he : gap Q = 0) (hg : Guard M Q)
    (hm : M.m₂ < M.m₃) : curvature M Q 0 < 0 := by
  have hb : base Q < 0 := sub_neg.mpr hg.short_base
  have hp := signed_curvature hm.ne hq he hb.ne
  exact neg_of_mul_pos_right hp (mul_neg_of_pos_of_neg (sub_pos.mpr hm) hb).le

lemma Drop.depart (H : Drop M T q v) (hg : Guard M (q 0)) (he : gap (q 0) = 0)
    {c : ℝ} (hc : c < 0) (hd : ∀ u ∈ Icc 0 T, curvature M (q u) (v u) < c) :
    Strict M (q T) (v T) := by
  apply H.strict hg
  intro u hu
  have hh := H.gap_bound (s := -1) (c := -c)
    (fun t ht => by linarith only [hd t ht]) (Ioc_subset_Icc_self hu)
  rw [he] at hh
  linarith only [hh,mul_pos (neg_pos.mpr hc) (sq_pos_of_pos hu.1)]

theorem tall_neighborhood [ProperSpace E] (hq : triangle Q) (he : gap Q = 0)
    (hg : Guard M Q) (hm : M.m₂ < M.m₃) : ∀ᶠ X in 𝓝 Q, Lands M X := by
  have hc := tall_curvature hq he hg hm
  have hw : ∀ᶠ z : State E in 𝓝 (Q,0), curvature M z.1 z.2 < curvature M Q 0 / 2 :=
    (curvature_cont M hq 0).eventually (gt_mem_nhds (by linarith only [hc]))
  obtain ⟨t,ht,f,hf,h⟩ := continuous_release M hq hw
  obtain ⟨h₀,H,hu⟩ := h.self_of_nhds
  have hh := H.depart (by rw [h₀];exact hg) (by rw [h₀];exact he)
    (div_neg_of_neg_of_pos hc (by norm_num : (0:ℝ)<2)) hu
  have hs := hh.near (H.rank t (right_mem_Icc.mpr ht.le))
  filter_upwards [h,hg.near,hf.eventually hs] with X hx hguard hp
  rw [← hx.1] at hguard ⊢
  exact hx.2.1.terminal hguard hp.strong

end ThreeBody.Release

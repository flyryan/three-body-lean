module

public import ThreeBody.OpenSigns
public import ThreeBody.ContinuousRelease

/-! # A whole neighborhood reaches the same middle body -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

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

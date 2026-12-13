module

public import ThreeBody.LineLabels

/-! # A pair that keeps turning cannot stop at a center-of-mass tie -/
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

end ThreeBody.Release

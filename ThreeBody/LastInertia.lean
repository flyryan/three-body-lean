module

public import ThreeBody.BrakeEndpoint
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # A strictly decreasing final size even at a binary collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

lemma force_separated {x y u v : E} (h : D.Regular x y)
    (hs : ∃ i, 0 < D.sep u v i) : 0 < (D.force x y).Q u v := by
  obtain ⟨i,hi⟩ := hs
  rw [Euler.force_eq]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ i,?_⟩
  · exact mul_nonneg (div_pos (D.pos j) (pow_pos (h j) _)).le (sq_nonneg _)
  exact mul_pos (div_pos (D.pos i) (pow_pos (h i) _)) (sq_pos_of_pos hi)

namespace Arc
variable (H : Arc D T P)
include H

theorem fixed_end :
    Tendsto (fun u => (P.tensor u).Q (P.x T) (P.y T)) (𝓝[<] T)
      (𝓝 (cost D P T + P.h D 0*T)) := by
  let l := cost D P T + P.h D 0*T
  have hl : l ≤ 0 := le_of_tendsto H.radial_limit
    (eventually_of_mem (Ico_mem_nhdsLT H.time) fun u hu => by
      rw [← H.radial_form hu];exact H.nonpos hu _ _)
  have ha : Tendsto (fun u => gauge (P.tensor u) (P.x u) (P.y u)) (𝓝[<] T) (𝓝 (√(-l))) := by
    apply H.radial_limit.neg.sqrt.congr'
    filter_upwards [Ico_mem_nhdsLT H.time] with u hu
    rw [gauge,H.radial_form hu]
  have hh := ((ha.add (H.small_change H)).pow 2).neg
  rw [add_zero,sq_sqrt (neg_nonneg.mpr hl),neg_neg] at hh
  apply hh.congr'
  filter_upwards [Ico_mem_nhdsLT H.time] with u hu
  rw [change,add_sub_cancel,gauge_sq (H.nonpos hu),neg_neg]

theorem end_negative (hs : ∃ i, 0 < D.sep (P.x T) (P.y T) i) :
    cost D P T + P.h D 0*T < 0 := by
  have hm : StrictAntiOn (fun u => (P.tensor u).Q (P.x T) (P.y T)) (Ico 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico _ _) (H.fixed_cont _ _)
    rw [interior_Ico]
    intro u hu
    rw [((H.fan.jet hu).fixed _ _).deriv,Euler.matrix_zero]
    exact sub_neg.mpr ((neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans_lt
      (force_separated (H.regular (Ioo_subset_Ico_self hu)) hs))
  obtain ⟨t,ht,ht'⟩ := exists_between H.time
  have hi : t ∈ Ico 0 T := ⟨ht.le,ht'⟩
  apply lt_of_le_of_lt _ ((hm H.start hi ht).trans_le (H.initial _ _))
  apply le_of_tendsto H.fixed_end
  filter_upwards [Ioo_mem_nhdsLT ht'] with u hu
  exact (hm hi ⟨(ht.trans hu.1).le,hu.2⟩ hu.1).le

theorem end_deriv :
    HasDerivWithinAt P.I (2*(cost D P T + P.h D 0*T)) (Iic T) T := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt P.I (2*P.radial t) t := by
    have hf := H.flow t (Ioo_subset_Ico_self ht)
    convert! hf.dx.norm_sq.add hf.dy.norm_sq using 1
    unfold Path.radial
    ring
  have hc : ContinuousOn P.I (Icc 0 T) := (H.xc.norm.pow 2).add (H.yc.norm.pow 2)
  refine hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    ((hc T (right_mem_Icc.mpr H.time.le)).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT H.time) ?_
  apply (H.radial_limit.const_mul 2).congr'
  filter_upwards [Ioo_mem_nhdsLT H.time] with u hu
  exact (hd u hu).deriv.symm

end Arc

end ThreeBody.Brake

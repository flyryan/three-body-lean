module

public import ThreeBody.SevenTable

/-! # A sign bracket and the error in locating a minimum between samples -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven
/-- The variable can be physical time or a parameter increasing along a
trajectory. d is separation and g is a signed rate. k may vary with time.
These hypotheses are the mathematical conditions a solver has to justify. -/
structure Bracket (d g k : ℝ → ℝ) (a b m : ℝ) : Prop where
  increases : 0 < m
  order : a < b
  start : g a < 0
  finish : 0 < g b
  rate_cont : ContinuousOn g (Icc a b)
  rate_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t
  lower : ∀ t ∈ Ioo a b, m ≤ deriv g t
  distance_cont : ContinuousOn d (Icc a b)
  factor : ∀ t ∈ Ioo a b, 0 < k t
  slope : ∀ t ∈ Ioo a b, HasDerivAt d (k t*g t) t

namespace Bracket
variable {d g k : ℝ → ℝ} {a b m u z R : ℝ} (H : Bracket d g k a b m)
include H

lemma increase {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    m*(y-x) ≤ g y-g x := by
  apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv H.rate_cont _ _ x hx y hy hxy
  · rw [interior_Icc]
    exact fun t ht => (H.rate_diff t ht).differentiableWithinAt
  rw [interior_Icc]
  exact H.lower

theorem strict : StrictMonoOn g (Icc a b) := by
  intro x hx y hy h
  exact sub_pos.mp ((mul_pos H.increases (sub_pos.mpr h)).trans_le (H.increase hx hy h.le))

theorem root : ∃! t, t ∈ Ioo a b ∧ g t = 0 := by
  obtain ⟨t,ht,hg⟩ := intermediate_value_Ioo H.order.le H.rate_cont
    (show (0:ℝ) ∈ Ioo _ _ from ⟨H.start,H.finish⟩)
  exact ⟨t,⟨ht,hg⟩,fun s hs => H.strict.injOn (Ioo_subset_Icc_self hs.1)
    (Ioo_subset_Icc_self ht) (hs.2.trans hg.symm)⟩

theorem least (hu : u ∈ Ioo a b) (hg : g u = 0) :
    ∀ y ∈ Icc a b, y ≠ u → d u < d y := by
  have h₀ : u ∈ Icc a b := Ioo_subset_Icc_self hu
  intro y hy hn
  rcases lt_or_gt_of_ne hn with h|h
  · have ha : StrictAntiOn d (Icc a u) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (H.distance_cont.mono (Icc_subset_Icc_right hu.2.le)) ?_
      rw [interior_Icc]
      intro t ht
      have ht' : t ∈ Ioo a b := ⟨ht.1,ht.2.trans hu.2⟩
      rw [(H.slope _ ht').deriv]
      exact mul_neg_of_pos_of_neg (H.factor _ ht')
        ((H.strict (Ioo_subset_Icc_self ht') h₀ ht.2).trans_eq hg)
    exact ha ⟨hy.1,h.le⟩ (right_mem_Icc.mpr hu.1.le) h
  have hb : StrictMonoOn d (Icc u b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (H.distance_cont.mono (Icc_subset_Icc_left hu.1.le)) ?_
    rw [interior_Icc]
    intro t ht
    have ht' : t ∈ Ioo a b := ⟨hu.1.trans ht.1,ht.2⟩
    rw [(H.slope _ ht').deriv]
    exact mul_pos (H.factor _ ht')
      (hg.symm.trans_lt (H.strict h₀ (Ioo_subset_Icc_self ht') ht.1))
  exact hb (left_mem_Icc.mpr hu.2.le) ⟨h.le,hy.2⟩ h

theorem minimum_iff (hu : u ∈ Ioo a b) : IsLocalMin d u ↔ g u = 0 := by
  constructor
  · intro h
    exact (mul_eq_zero.mp (h.hasDerivAt_eq_zero (H.slope _ hu))).resolve_left
      (H.factor _ hu).ne'
  intro h
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
  by_cases he : t = u
  · subst t; exact le_rfl
  exact (H.least hu h t (Ioo_subset_Icc_self ht) he).le

theorem one_minimum : ∃! t, t ∈ Ioo a b ∧ IsLocalMin d t := by
  obtain ⟨t,⟨ht,hg⟩,he⟩ := H.root
  exact ⟨t,⟨ht,(H.minimum_iff ht).mpr hg⟩,fun s hs =>
    he s ⟨hs.1,(H.minimum_iff hs.1).mp hs.2⟩⟩

/-- R bounds the residual of an approximate zero at z. -/
theorem residual (hu : u ∈ Ioo a b) (hd : IsLocalMin d u)
    (hz : z ∈ Icc a b) (hr : |g z| ≤ R) : |z-u| ≤ R/m := by
  have hf := (H.minimum_iff hu).mp hd
  have hu' := Ioo_subset_Icc_self hu
  rw [le_div_iff₀ H.increases]
  rcases le_total u z with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [H.increase hu' hz h,hf,(abs_le.mp hr).2]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [H.increase hz hu' h,hf,(abs_le.mp hr).1]

end Bracket

end Seven

end ThreeBody

module

public import ThreeBody.BinaryBand

/-! # A flat release ending at a binary cannot change the longest side -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Binary
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r u h d a b c k p l : ℝ} {q v : ℝ → Bodies E} {M : Masses} {Q V : Bodies E}

/-- Sixteen times the squared area, in three ordinary lengths. -/
def heron (a b c : ℝ) := b^2 * (2*(a^2+c^2)-b^2) - (a^2-c^2)^2
def areaSq (s : Triple) := heron s.1 s.2.1 s.2.2

theorem area_eq_lengths (Q : Bodies E) :
    areaSq (distances Q) = 4*(Round.sides Q).det := by
  simp only [areaSq,heron,distances,Round.sides,Round.gram,Form.det,← gap_sum,norm_add_sq_real]
  ring

lemma area_cont : Continuous areaSq := by unfold areaSq heron;fun_prop

lemma mass_area (M : Masses) (Q : Bodies E) :
    4 * sheet M Q = (M.m₂+M.m₃)^2 * areaSq (distances Q) := by
  rw [sheet,Axis.area_eq,area_eq_lengths]
  ring

theorem area_decreases (H : Contact M T q v) :
    StrictAntiOn (fun t => sheet M (q t)) (Icc 0 T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ((sheet_cont M).comp_continuousOn H.continuous)
  rw [interior_Icc]
  intro s hs
  change deriv (fun u => sheet M (q u)) s < 0
  rw [(sheet_deriv H.segment hs).deriv]
  obtain ⟨a,ha,G⟩ := H.before (Ioo_subset_Ico_self hs)
  obtain ⟨hu,hv⟩ := G.rates_negative ⟨hs.1,ha.2⟩
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (add_neg hu hv))
    (positive M (H.rank _ (Ioo_subset_Ico_self hs)))

lemma flat_at (H : Contact M T q v) (ht : t ∈ Icc 0 T)
    (hi : areaSq (distances (q 0)) < a) : areaSq (distances (q t)) < a := by
  refine lt_of_le_of_lt ?_ hi
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (add_pos M.h₂ M.h₃))
  rw [← mass_area,← mass_area]
  exact mul_le_mul_of_nonneg_left ((area_decreases H).antitoneOn
    (left_mem_Icc.mpr H.time.le) ht ht.1) (by norm_num)

lemma tie_area (hp : 0 < p) (ha : p ≤ a) (hc : p ≤ c) (he : b = max a c) :
    p^4 ≤ heron a b c := by
  unfold heron
  rcases le_total a c with h|h
  · rw [he,max_eq_right h]
    have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp.le.trans ha) h 2)
      (sq_nonneg a)
    linarith only [hw,pow_le_pow_left₀ hp.le ha 4,show 0 ≤ a^4 by positivity]
  rw [he,max_eq_left h]
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp.le.trans hc) h 2)
    (sq_nonneg c)
  linarith only [hw,pow_le_pow_left₀ hp.le hc 4,show 0 ≤ c^4 by positivity]

theorem no_tie {D : Band} (H : EndPair D T q v)
    (hi : areaSq (distances (q 0)) < D.margin^4) (ht : t ∈ Icc 0 T) :
    (distances (q t)).2.1 < max (distances (q t)).1 (distances (q t)).2.2 := by
  by_contra! he
  have hs := (distances_cont.comp_continuousOn H.continuous)
  have hc : ContinuousOn (fun u => max (distances (q u)).1 (distances (q u)).2.2) (Icc 0 T) :=
    (show Continuous (fun x : Triple => max x.1 x.2.2) by fun_prop).comp_continuousOn hs
  have hz : (distances (q T)).2.1 ≤ max (distances (q T)).1 (distances (q T)).2.2 := by
    obtain ⟨r,hr,hh⟩ := H.target
    rw [hh,max_self]
    exact D.hl.le.trans hr.1
  obtain ⟨s,h,hh⟩ := isPreconnected_Icc.intermediate_value₂ ht (right_mem_Icc.mpr H.time.le)
    hc hs.snd.fst he hz
  exact (flat_at H.toContact h hi).not_ge
    (tie_area D.margin_pos (H.outer h).1 (H.outer h).2 hh.symm)

end ThreeBody.Release.Binary

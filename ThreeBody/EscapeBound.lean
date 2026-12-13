module

public import ThreeBody.EscapeTail

/-! # Uniform speed, separation and binding of the reference pair -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {a b Y Q h : ℝ → ℝ} {T t u : ℝ}

namespace Rising
variable (H : Rising a b Y Q h T)
include H

lemma clearance (ht : t ∈ Icc 0 T) : 1/2 ≤ sep (a t) (Y t) := by
  rcases le_total (Y t) (2/3) with h|h
  · exact (floor_min _).trans ((H.initial ht h).d_lower (right_mem_Icc.mpr ht.1))
  exact le_trans (by norm_num : (1:ℝ)/2 ≤ 2/3) (h.trans (y_le_sep _ _))

lemma all_margin (ht : t ∈ Icc 0 T) : 6/sep (a t) (Y t) + marginQ < Q t^2 := by
  rcases le_total (Y t) (2/3) with h|h
  · have G := H.initial ht h
    have hi := right_mem_Icc.mpr ht.1
    have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6)
      (floor_pos _) (G.d_lower hi)
    have h8 : 8/floorD (Y t) = 8 * (1/floorD (Y t)) := by ring
    have h6 : 6/floorD (Y t) = 6 * (1/floorD (Y t)) := by ring
    unfold marginQ
    linarith only [he,G.speed_lower hi,G.inverse_floor hi,h8,h6]
  have hy := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2/3) h
  exact (add_le_add_left (div_le_div_of_nonneg_left (by norm_num) hy (y_le_sep (a t) _))
      marginQ).trans_lt (H.tail_margin ht h)

/-- The inner energy remains strictly negative, with an explicit margin. -/
lemma binding (ht : t ∈ Icc 0 T) : h t < -10/77 := by
  have hh := H.all_margin ht
  unfold marginQ at hh
  have h6 : 6/sep (a t) (Y t) = 3*(2/sep (a t) (Y t)) := by ring
  linarith only [H.energy ht,hh,h6]

lemma energy_min (ht : t ∈ Icc 0 T) : -5 ≤ h t := by
  have he := pow_le_pow_left₀ (H.Q_pos ht).le (H.slow ht) 2
  have hh := div_pos (by norm_num : (0:ℝ) < 2) (H.pos _ ht)
  linarith only [H.energy ht,he,hh]

lemma size (ht : t ∈ Icc 0 T) : a t ^ 2 < 77/10 := by
  by_contra! he
  have hv := mul_lt_mul_of_pos_right (H.binding ht)
    (lt_of_lt_of_le (by norm_num) he)
  linarith only [hv,he,H.shell ht,sq_nonneg (b t)]

lemma root_bound (ht : t ∈ Icc 0 T) : |a t| ≤ 3 := by
  apply abs_le_of_sq_le_sq _ (by norm_num)
  linarith only [H.size ht]

lemma speed_bound (ht : t ∈ Icc 0 T) : |b t| ≤ 1 := by
  apply abs_le_of_sq_le_sq _ one_pos.le
  rw [H.shell ht,one_pow]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    ((H.binding ht).le.trans (by norm_num)) (sq_nonneg _))

end Rising

end ThreeBody.Release.Escape

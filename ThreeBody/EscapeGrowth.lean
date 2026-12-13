module

public import ThreeBody.EscapeBound

/-! # Height bounds without separating consecutive binary contacts -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {a b Y Q h : ℝ → ℝ} {T t u : ℝ}

namespace Rising
variable (H : Rising a b Y Q h T)
include H

lemma height_upper (ht : t ∈ Icc 0 T) : Y t ≤ 32*t := by
  have h : Y t-32*t ≤ Y 0-32*0 := by
    apply decreasing (f := fun r => Y r-32*r) ht.1
    intro r hr
    have hi := Icc_subset_Icc_right ht.2 hr
    have he := mul_le_mul (H.size hi).le (H.slow hi) (H.Q_pos hi).le (by norm_num)
    exact ⟨_,(H.dY _ hi).sub ((hasDerivAt_id' r).const_mul 32),by linarith only [he]⟩
  rw [H.Y0] at h
  linarith only [h]

lemma turn_cost (ht : t ∈ Icc 0 T) :
    a t^6/(2*sep (a t) (Y t)^3) ≤ 4*a t^2 := by
  have hp := H.pos _ ht
  have hx : a t^4 ≤ 4*sep (a t) (Y t)^2 := by
    rw [sep_sq]
    linarith only [sq_nonneg (Y t)]
  calc
    _ = a t^2 * a t^4 / (2*sep (a t) (Y t)^3) := by ring
    _ ≤ a t^2 * (4*sep (a t) (Y t)^2) / (2*sep (a t) (Y t)^3) := by gcongr
    _ = a t^2 * (2/sep (a t) (Y t)) := by field_simp; norm_num
    _ ≤ _ := by
      rw [mul_comm 4]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [div_le_iff₀ hp]
      linarith only [H.clearance ht]

lemma dab (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun r => a r*b r)
      (1+2*h t*a t^2 - a t^6/(2*sep (a t) (Y t)^3)) t := by
  have := H.pos _ ht
  convert! (H.da _ ht).mul (H.db _ ht) using 1
  rw [← sq,H.shell ht]
  field_simp
  ring

/-- This comparison with regularized time remains valid at a = 0. -/
theorem height_lower (ht : t ∈ Icc 0 T) : t ≤ 3 + 42*Y t := by
  let f (r : ℝ) := a r*b r+42*Y r-r
  have hg : f 0 ≤ f t := by
    apply increasing ht.1
    intro r hr
    have hi := Icc_subset_Icc_right ht.2 hr
    refine ⟨_,((H.dab hi).add ((H.dY _ hi).const_mul 42)).sub (hasDerivAt_id' r),?_⟩
    linarith only [mul_le_mul_of_nonneg_right (H.energy_min hi) (sq_nonneg (a r)),
      mul_le_mul_of_nonneg_left (H.up _ hi) (sq_nonneg (a r)),H.turn_cost hi]
  have hh : a t*b t ≤ 3*1 := (le_abs_self (a t*b t)).trans (by
    rw [abs_mul]
    exact mul_le_mul (H.root_bound ht) (H.speed_bound ht) (abs_nonneg _) (by norm_num))
  unfold f at hg
  rw [H.b0,H.Y0] at hg
  linarith only [hh,hg]

end Rising

end ThreeBody.Release.Escape

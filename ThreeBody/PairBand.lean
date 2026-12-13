module

public import ThreeBody.Relabel

/-! # A bound on the possible offset of the equal-distance locus -/
@[expose] public section
noncomputable section
open Real Set
namespace ThreeBody.Axis

/-- The two endpoints have product one. This controls both signs of
the mass difference, including the case of equal pair masses. -/
def high (z : ℝ) := (1+√(1-z))/√z
def low (z : ℝ) := (1-√(1-z))/√z
def band (d z : ℝ) := (d+|d| *√(1-z))/√z

lemma high_pos {z : ℝ} (h : 0 < z) : 0 < high z := by unfold high;positivity

lemma low_high {z : ℝ} (h : z ∈ Ioc 0 1) : low z * high z = 1 := by
  unfold low high
  rw [div_mul_div_comm,show (1-√(1-z))*(1+√(1-z)) = 1-(√(1-z))^2 by ring,
    sq_sqrt (sub_nonneg.mpr h.2),sub_sub_cancel,mul_self_sqrt h.1.le,div_self h.1.ne']

lemma high_anti : AntitoneOn high (Ioc 0 1) := by
  intro a ha b hb hab
  apply div_le_div₀ (by positivity) _ (sqrt_pos.mpr ha.1) (sqrt_le_sqrt hab)
  exact add_le_add le_rfl (sqrt_le_sqrt (sub_le_sub_left hab 1))

lemma low_mono : MonotoneOn low (Ioc 0 1) := by
  intro a ha b hb hab
  have he {z : ℝ} (hz : z ∈ Ioc 0 1) : low z = (high z)⁻¹ := by
    apply mul_right_cancel₀ (high_pos hz.1).ne'
    rw [low_high hz,inv_mul_cancel₀ (high_pos hz.1).ne']
  rw [he ha,he hb]
  exact inv_anti₀ (high_pos hb.1) (high_anti ha hb hab)

theorem band_anti (d : ℝ) : AntitoneOn (band d) (Ioc 0 1) := by
  rcases le_total 0 d with hd|hd
  · have he (z : ℝ) : band d z = d*high z := by
      rw [band,abs_of_nonneg hd,high]
      ring
    exact fun _ ha _ hb hab => by
      rw [he,he]
      exact mul_le_mul_of_nonneg_left (high_anti ha hb hab) hd
  have he (z : ℝ) : band d z = d*low z := by
    rw [band,abs_of_nonpos hd,low]
    ring
  exact fun _ ha _ hb hab => by
    rw [he,he]
    exact mul_le_mul_of_nonpos_left (low_mono ha hb hab) hd

theorem band_bound {z u : ℝ} (d : ℝ) (h : (u-1)^2 ≤ 1-z) :
    d*u ≤ d+|d| *√(1-z) := by
  have ha : |u-1| ≤ √(1-z) := abs_le_sqrt h
  have hh := mul_le_mul_of_nonneg_left ha (abs_nonneg d)
  rw [← abs_mul] at hh
  linarith only [(le_abs_self _).trans hh]

theorem band_one (d : ℝ) : band d 1 = d := by simp [band]

end ThreeBody.Axis

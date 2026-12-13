module

public import ThreeBody.PhysicalForces
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Rates of the inverse-square field on arbitrary planar curves -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {x y x' y' z w d : ℂ} {R B t : ℝ}

/-- Disturbing acceleration in the square-root equation for the near pair. -/
def TF (x y : ℂ) := (1/2:ℝ) • (pull (y - (1/2:ℝ) • x) - pull (y + (1/2:ℝ) • x))

/-- Acceleration of the outer Jacobi vector. -/
def GF (x y : ℂ) := (-3/2:ℝ) • (pull (y - (1/2:ℝ) • x) + pull (y + (1/2:ℝ) • x))

namespace Tide

def axis (z : ℂ) := ‖z‖⁻¹ • z
def response (z d : ℂ) := d - (3*⟪axis z,d⟫) • axis z
def rate (z d : ℂ) := (‖z‖⁻¹)^3 • response z d

lemma pull_deriv {f : ℝ → ℂ} (h : HasDerivAt f d t) (hz : 0 < ‖f t‖) :
    HasDerivAt (fun r => pull (f r)) (rate (f t) d) t := by
  have hn := h.norm_sq.sqrt (sq_pos_of_pos hz).ne'
  simp only [sqrt_sq (norm_nonneg _)] at hn
  have hi := (hn.pow 3).inv (show ((fun r => ‖f r‖)^3) t ≠ 0 from (pow_pos hz 3).ne')
  have hh := hi.smul h
  convert! hh using 1
  simp only [rate,response,axis,real_inner_smul_left,Pi.pow_apply,Pi.inv_apply,
    Nat.cast_ofNat,show 3 - 1 = (2 : ℕ) by decide]
  match_scalars <;> field_simp

lemma axis_unit (hz : 0 < ‖z‖) : ‖axis z‖ = 1 := by
  rw [axis,norm_smul_of_nonneg (inv_pos.mpr hz).le,inv_mul_cancel₀ hz.ne']

lemma axis_scale (hz : 0 < ‖z‖) : ‖z‖ • axis z = z := by
  rw [axis,smul_smul,mul_inv_cancel₀ hz.ne',one_smul]

lemma axis_diff (hz : 0 < ‖z‖) (hw : 0 < ‖w‖) (hb : ‖z‖⁻¹ ≤ B) :
    ‖axis z - axis w‖ ≤ 2*B*‖z-w‖ := by
  have hi : ‖z‖ • (axis z - axis w) = (z-w) + (‖w‖ - ‖z‖) • axis w := by
    rw [smul_sub,sub_smul,axis_scale hz,axis_scale hw]
    abel
  have h : ‖z‖ * ‖axis z - axis w‖ ≤ 2*‖z-w‖ := by
    rw [← norm_smul_of_nonneg hz.le,hi]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,axis_unit hw,mul_one,abs_sub_comm]
    linarith only [abs_norm_sub_norm_le z w]
  calc
    ‖axis z - axis w‖ = ‖z‖⁻¹ * (‖z‖ * ‖axis z - axis w‖) := by
      rw [inv_mul_cancel_left₀ hz.ne']
    _ ≤ B * (2 * ‖z-w‖) := mul_le_mul hb h (by positivity) ((inv_pos.mpr hz).le.trans hb)
    _ = _ := by ring

lemma response_bound (hz : 0 < ‖z‖) (d : ℂ) : ‖response z d‖ ≤ 4*‖d‖ := by
  have hh := abs_real_inner_le_norm (axis z) d
  rw [axis_unit hz,one_mul] at hh
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_mul,axis_unit hz,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith only [hh]


lemma response_diff (hz : 0 < ‖z‖) (hw : 0 < ‖w‖) (d : ℂ) :
    ‖response z d - response w d‖ ≤ 6*‖axis z-axis w‖*‖d‖ := by
  have hh : response z d - response w d =
      -(3*⟪axis z,d⟫) • (axis z-axis w) - (3*⟪axis z-axis w,d⟫) • axis w := by
    rw [response,response,inner_sub_left]
    module
  have h₁ := abs_real_inner_le_norm (axis z) d
  rw [axis_unit hz,one_mul] at h₁
  rw [hh]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_mul,axis_unit hw,
    abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (norm_nonneg (axis z-axis w)),
    abs_real_inner_le_norm (axis z-axis w) d]

end Tide

end ThreeBody.Release.Escape

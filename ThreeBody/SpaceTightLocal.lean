module

public import ThreeBody.SpaceTightStep

/-! # One rescaled step with explicit truncation and roundoff -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Steps
variable {M : Masses} {e s t u : ℝ} {z : ℝ → Phase} {v w : ℝ → Sphere}
  {A B : Sphere} {N j m p : ℕ} {angles : ℕ → ℝ} {Y : ℕ → Sphere}

theorem tight_local (hv : Bounded M e v) (ha : sq (v s) = 1)
    (hu : |u| ≤ 1/2) (hd : dev (v s - B) ≤ 1/16) (N : ℕ)
    (hr : ‖advance M e N u B - A‖ ≤ (1/2:ℝ)^N) :
    dev (v (s + expanded (width M e) u) - A) ≤
      (25/24) * dev (v s - B) + 21*(1/2:ℝ)^N := by
  obtain ⟨w,h₀,hw⟩ := ball_flow M e (shrink_ball B)
  have h := (hv.shift s).dev_step hw (half_short (width_pos M e) hu)
  rw [add_zero,h₀] at h
  have h₁ := hw.tail hu N
  rw [h₀] at h₁
  have h₂ := shrink_local ha hd
  have h₃ := ((norm_sub_le_norm_sub_add_norm_sub
    (w (expanded (width M e) u)) (advance M e N u B) A).trans (add_le_add h₁ hr))
  have h₄ := (dev_block _).trans (mul_le_mul_of_nonneg_left h₃ (by norm_num))
  refine (dev_triangle _ (w (expanded (width M e) u)) _).trans ?_
  linarith only [h,h₂,h₄,dev_nonneg (v s - B)]

def tightTerms (p m : ℕ) := max p 4 + (m+15)/16 + 9

def allowance (N j : ℕ) := (507*(25/24:ℝ)^j-504)*(1/2:ℝ)^N

lemma allowance_first (N : ℕ) : allowance N 0 = 3*(1/2:ℝ)^N := by
  unfold allowance
  ring

lemma allowance_step (N j : ℕ) :
    allowance N (j+1) = (25/24)*allowance N j + 21*(1/2:ℝ)^N := by
  unfold allowance
  ring

lemma allowance_bound (hj : j ≤ m) (p : ℕ) :
    allowance (tightTerms p m) j < (1/2:ℝ)^(max p 4) := by
  let d := (m+15)/16
  have hg : (25/24:ℝ)^j ≤ 2^d := by
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 25/24)
      (by unfold d; omega : j ≤ 16*d)).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hx : 2^d * (1/2:ℝ)^d = 1 := by rw [← mul_pow]; norm_num
  have h₁ : 507*(25/24:ℝ)^j - 504 < 512*(2:ℝ)^d := by
    linarith only [hg,show (0:ℝ) < 2^d by positivity]
  apply (mul_lt_mul_of_pos_right h₁ (by positivity : 0 < (1/2:ℝ)^tightTerms p m)).trans_eq
  change 512*(2:ℝ)^d * (1/2)^(max p 4 + d + 9) = _
  rw [pow_add,pow_add]
  linear_combination (1/2:ℝ)^(max p 4) * hx

lemma allowance_small (hj : j ≤ m) (p : ℕ) :
    allowance (tightTerms p m) j ≤ 1/16 := by
  refine (allowance_bound hj p).le.trans ?_
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (le_max_right p 4)).trans_eq (by norm_num)

end Steps

end ThreeBody.Space

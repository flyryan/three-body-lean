module

public import ThreeBody.SpaceFlyoutPeriQuartic

/-! # Comparing two apses when the launch and observation indices are exchanged -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
lemma quadratic_defect (G₁ : Peri h j r) (G₂ : Peri H J R)
    (hd : 0 < d) (hw : 480 ≤ x) (hs : x*d^2 ≤ 1/10)
    (hj : |j| ≤ 101/100*d) (hJ : |J| ≤ 101/100*d)
    (hl : 246/1000*d^2 ≤ R) (he : |j+J| ≤ 4*d/x) :
    |r/R-1| ≤ (33/4)/x := by
  have hx : 0 < x := by linarith only [hw]
  have hr : 0 < R := by linarith only [hl,sq_pos_of_pos hd]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hj 4
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hJ 4
  have ha : |j-J| ≤ 202/100*d := by linarith only [abs_sub j J,hj,hJ]
  have hb := mul_le_mul he ha (abs_nonneg _) (by positivity)
  rw [← abs_mul,←sq_sub_sq] at hb
  have hs₁ : x*j^4 ≤ (11/100)*d^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs] at h₁
    linarith only [mul_le_mul_of_nonneg_left h₁ hx.le,
      mul_le_mul_of_nonneg_right hs (sq_nonneg d),sq_nonneg d]
  have hs₂ : x*J^4 ≤ (11/100)*d^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs] at h₂
    linarith only [mul_le_mul_of_nonneg_left h₂ hx.le,
      mul_le_mul_of_nonneg_right hs (sq_nonneg d),sq_nonneg d]
  rw [div_mul_eq_mul_div,(le_div_iff₀ hx)] at hb
  rw [div_sub_one hr.ne',abs_div,abs_of_pos hr,div_le_div_iff₀ hr hx,←abs_of_pos hx,←abs_mul,abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (neg_le_abs (j^2-J^2)) hx.le,hb,
      mul_le_mul_of_nonneg_left G₁.range.1 hx.le,
      mul_le_mul_of_nonneg_left G₂.correction.2 hx.le,hs₂,hl,sq_nonneg d]
  · linarith only [mul_le_mul_of_nonneg_right (le_abs_self (j^2-J^2)) hx.le,hb,
      mul_le_mul_of_nonneg_left G₂.range.1 hx.le,
      mul_le_mul_of_nonneg_left G₁.correction.2 hx.le,hs₁,hl,sq_nonneg d]

end Tidal.Shooting.Depth

end ThreeBody.Space

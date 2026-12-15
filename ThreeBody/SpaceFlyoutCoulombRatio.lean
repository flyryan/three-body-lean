module

public import ThreeBody.SpaceFlyoutCoulombDepth

/-! # A strict direction of approach and recovery of the exterior speed -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
/-- No reference epoch or limiting phase is required to measure this ratio. -/
def ratio (f : ℝ → Triple3) (b t : ℝ) := (t/log t)*(1-t^4*lengthAt f t/b)

theorem Corrected.ratio_limit (h : Corrected M f W C) (hb : 0 < ‖C‖^2/(2*gm M)) :
    Tendsto (ratio f (‖C‖^2/(2*gm M))) (minima f) (𝓝 (4*shift M W)) := by
  let b := ‖C‖^2/(2*gm M)
  have hh : 0 < b := hb
  have he : Tendsto (fun t => (t/log t)*(t^4*lengthAt f t-b)) (minima f)
      (𝓝 (-4*shift M W*b)) := h.2.1
  have hv := he.neg.div_const b
  rw [show -(-4*shift M W*b)/b = 4*shift M W by field_simp] at hv
  apply hv.congr'
  filter_upwards with t
  change -((t/log t)*(t^4*lengthAt f t-b))/b = ratio f b t
  unfold ratio
  field_simp
  ring

theorem Corrected.below (h : Corrected M f W C) (hw : 0 < ‖W‖)
    (hb : 0 < ‖C‖^2/(2*gm M)) :
    ∀ᶠ t in minima f, lengthAt f t < (‖C‖^2/(2*gm M))/t^4 := by
  have hq := shift_pos M hw
  have hh := h.2.1
  filter_upwards [hh.eventually (gt_mem_nhds (by
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hq) hb)),
    (eventually_gt_atTop (1:ℝ)).filter_mono Average.minima_top] with t ht ht'
  have hp := zero_lt_one.trans ht'
  have hl := div_pos hp (Real.log_pos ht')
  rw [lt_div_iff₀ (by positivity),mul_comm]
  exact sub_neg.mp (neg_of_mul_neg_right ht hl.le)

end Tidal.LongRange

end ThreeBody.Space

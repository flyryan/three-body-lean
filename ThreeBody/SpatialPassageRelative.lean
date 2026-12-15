module

public import ThreeBody.SpatialPassageRegime

/-! # The limiting speed scale at closest approach -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
variable (g : Approach M f m C d W)
include g

lemma product : Tendsto (fun t => lengthAt f t * ‖pair (deriv f t)‖^2)
    (minima f) (𝓝 (2*gm M)) := by
  let z := g.clock.some
  have hh := Average.denominator z
  apply hh.congr'
  filter_upwards [(away g).filter_mono minima_top,(regular g).filter_mono minima_top,
    z.late.filter_mono minima_top] with t ht ho hz
  rw [RadialPhase.instant_eq (z.physical hz) ho,specific,
    show ‖pair (f t)‖ = lengthAt f t by rfl]
  field_simp
  ring

lemma speed_sq : Tendsto (fun t => (‖pair (deriv f t)‖/t^m)^2)
    (minima f) (𝓝 (2*gm M/gap M C)) := by
  apply ((product g).div (depth g) (gap_pos g).ne').congr'
  filter_upwards [(away g).filter_mono minima_top,
    (eventually_gt_atTop (0:ℝ)).filter_mono minima_top] with t hr ht
  rw [Pi.div_apply,mul_comm 2 m,pow_mul]
  field_simp

lemma speed : Tendsto (fun t => ‖pair (deriv f t)‖/t^m)
    (minima f) (𝓝 (√(2*gm M/gap M C))) := by
  apply (speed_sq g).sqrt.congr'
  filter_upwards [(eventually_gt_atTop (0:ℝ)).filter_mono minima_top] with t ht
  exact Real.sqrt_sq (by positivity)

/-- At the repeated near misses the ordinary relative speed grows
without bound, along the filter of all local minima. -/
theorem unbounded : Tendsto (fun t => ‖pair (deriv f t)‖) (minima f) atTop := by
  have hp := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (gm_pos M)) (gap_pos g))
  have hs := ((tendsto_pow_atTop (α:=ℝ) g.power.ne').mono_left (minima_top (f:=f)))
  apply ((speed g).pos_mul_atTop hp hs).congr'
  filter_upwards [(eventually_gt_atTop (0:ℝ)).filter_mono minima_top] with t ht
  exact div_mul_cancel₀ _ (pow_pos ht _).ne'

end Tidal.Passage

end ThreeBody.Space

module

public import ThreeBody.SpatialAverageRemainder

/-! # The coefficient of the inverse-square tail from a bounded primitive -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats radial profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

variable {J P F : ℝ → E}

lemma suppressed (hJ : Tendsto J atTop (𝓝 U)) (hb : ∃ K, ∀ t, ‖P t‖ ≤ K)
    (hd : ∀ᶠ t in atTop, DifferentiableAt ℝ J t)
    (he : Tendsto (fun t => t^3 • deriv J t - F t) atTop (𝓝 0))
    (hp : ∀ t, HasDerivAt P (F t-A) t) :
    Tendsto (fun t => t^2 • remainder J P U A t) atTop (𝓝 0) := by
  apply small_tail (decay hJ hb A)
  · filter_upwards [eventually_gt_atTop (0:ℝ),hd] with t ht hj
    exact (rate U ht hj (hp t)).differentiableAt
  have ht : Tendsto (fun t => t⁻¹ • P t) atTop (𝓝 0) := by
    simpa only [pow_one] using vanish hb (n:=1) one_ne_zero
  have hh := he.add (ht.const_smul (3:ℝ))
  rw [smul_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),hd] with t ht hj
  rw [(rate U ht hj (hp t)).deriv,simplify_rate ht]

/-- A periodic leading derivative is replaced by its time average.
The sign here is for the limit minus the current value. -/
theorem averaged (hJ : Tendsto J atTop (𝓝 U)) (hb : ∃ K, ∀ t, ‖P t‖ ≤ K)
    (hd : ∀ᶠ t in atTop, DifferentiableAt ℝ J t)
    (he : Tendsto (fun t => t^3 • deriv J t - F t) atTop (𝓝 0))
    (hp : ∀ t, HasDerivAt P (F t-A) t) :
    Tendsto (fun t => t^2 • (U-J t)) atTop (𝓝 ((1/2:ℝ) • A)) := by
  have hn : Tendsto (fun t => t⁻¹ • P t) atTop (𝓝 0) := by
    simpa only [pow_one] using vanish hb (n:=1) one_ne_zero
  have hh := ((suppressed hJ hb hd he hp).add hn).const_sub ((1/2:ℝ) • A)
  rw [add_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [remainder,smul_add,smul_sub,smul_smul,smul_inv_smul₀ (sq_pos_of_pos ht).ne',
    show t^2*(t^3)⁻¹ = t⁻¹ by field_simp]
  module

end Tidal.Average

end ThreeBody.Space

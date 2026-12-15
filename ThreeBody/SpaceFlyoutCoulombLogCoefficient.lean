module

public import ThreeBody.SpaceFlyoutCoulombMeasurements

/-! # The first correction to the size in three-body dispersion -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
variable (j : Forward M e D f)
include j

lemma finite_radial (he : 0 < e) (hf : Tendsto (score M e f) atTop (𝓝 a)) :
    Tendsto (fun t => t * (dilationAt M f t / radiusAt M f t - √(2*e))) atTop
      (𝓝 (a / (2*(2*e)))) := by
  have hp := mul_pos two_pos he
  have hr := Real.sqrt_pos.mpr hp
  have hu := Channel.ratio ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => j.radius_rate ht)
    (j.finite_rate hf)
  have hd := hu.mul ((j.finite_rate hf).add_const (√(2*e)))
  rw [←two_mul,mul_left_comm,←sq,Real.sq_sqrt hp.le] at hd
  apply (hf.div hd (by positivity)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),j.expanding] with t ht hx
  have hs := j.rad_pos ht.le
  have hk : 0 < dilationAt M f t + radiusAt M f t*√(2*e) := by positivity
  rw [Pi.div_apply,score,←j.rad_sq ht.le]
  field_simp
  linear_combination radiusAt M f t^2 * Real.sq_sqrt hp.le

lemma radius_log (he : 0 < e) (hf : Tendsto (score M e f) atTop (𝓝 a)) :
    Tendsto (fun t => (radiusAt M f t-√(2*e)*t)/log t) atTop
      (𝓝 (a / (2*(2*e)))) := by
  apply Channel.quotient Real.tendsto_log_atTop _ (finite_radial j he hf)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  refine ⟨_,(inv_pos.mpr ht).le,Real.hasDerivAt_log ht.ne',?_⟩
  convert! (j.radius_rate ht.le).sub ((hasDerivAt_id' t).const_mul (√(2*e))) using 1
  field_simp

lemma dispersed_log (he : 0 < e) (hf : Tendsto (score M e f) atTop (𝓝 a)) :
    Logarithmic (inertiaAt M f) (2*e) (a/(2*√(2*e))) := by
  have hp := mul_pos two_pos he
  have hr := Real.sqrt_pos.mpr hp
  have hu := Channel.ratio ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => j.radius_rate ht)
    (j.finite_rate hf)
  have hv := (radius_log j he hf).mul ((hu.add_const (√(2*e))).div_const 2)
  rw [show a/(2*(2*e))*((√(2*e)+√(2*e))/2) = a/(2*√(2*e)) by
    rw [←two_mul,mul_div_cancel_left₀ _ two_ne_zero]
    field_simp
    rw [Real.sq_sqrt hp.le];ring] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hp' := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  rw [←j.rad_sq hp'.le]
  field_simp
  linear_combination -t^2 * Real.sq_sqrt hp.le

theorem slow_excess (he : e = 0) (hf : Tendsto (score M e f) atTop (𝓝 a)) :
    Fractional (inertiaAt M f) (2*e) ((9/4*a)^2) := by
  apply ((j.zero_growth he hf).pow 2).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [he,mul_zero,zero_mul,sub_zero,←j.rad_sq ht]
  ring

end Inertia

end Tidal.LongRange

end ThreeBody.Space

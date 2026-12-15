module

public import ThreeBody.SpaceFlyoutCoulombParabola

/-! # Recover the escaping mass in the parabolic–elliptic case -/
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

open Ejection (Short radialSpeed radialAccel distance)
open Ejection.Cycle (masses)
open Detection (rho innerRadius outerRadius gravity positive_gravity)
open Forward (split_size)
open BoundedPair (binding binding_pos)
namespace Drifting

variable {d₀ ℓ₀ : ℝ}
open Shooting.Inclined (total angular_vector vector_eq)

namespace Remote
variable (j : Remote M e D f)

include j

lemma trace :
    Tendsto (fun t => inertiaAt M f t/rho M f t^2) atTop (𝓝 (outerMass M)) := by
  have hl : Tendsto (fun t => lengthAt f t/rho M f t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (j.outside.const_div_atTop (Ejection.scale M e))
    · filter_upwards [j.far] with t ht
      exact div_nonneg (norm_nonneg _) ht.2.2.le
    filter_upwards [j.inner,j.far] with t ht hh
    exact div_le_div_of_nonneg_right ht hh.2.2.le
  have hi := ((hl.pow 2).const_mul (innerMass M)).add_const (outerMass M)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hi
  apply hi.congr'
  filter_upwards [j.far] with t ht
  have hp := ht.2.2
  rw [split_size]
  field_simp

variable (he : ¬ Ejected D f)
include he

lemma full_speed :
    Tendsto (fun t => ‖deriv (jacobi M f) t‖^2 * rho M f t)
      atTop (𝓝 (2*Detection.gravity M)) := by
  have hh := (j.kinetic he).add j.tangent
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [j.far] with t ht
  rw [←tangent_identity ht.2.2]
  have hp := ht.2.2
  field_simp
  ring

lemma settles : Tendsto (deriv (jacobi M f)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hv := ((j.full_speed he).div_atTop j.outside).sqrt
  rw [Real.sqrt_zero] at hv
  apply hv.congr'
  filter_upwards [j.far] with t ht
  rw [mul_div_cancel_right₀ _ ht.2.2.ne',Real.sqrt_sq (norm_nonneg _)]

theorem drift_mark : Inertia.DriftMark M (inertiaAt M f) := by
  have h := (j.trace.pow 3).mul ((j.parabolic he).pow 2)
  rw [show outerMass M^3 * (9/2 * Detection.gravity M)^2 = (9/2)^2 * Inertia.marker M by
    rw [Detection.gravity,Inertia.marker];ring] at h
  apply h.congr'
  filter_upwards [j.far] with t ht
  rw [zero_mul,sub_zero]
  have hp := ht.2.2
  field_simp

end Remote

end Drifting

end Tidal.LongRange

end ThreeBody.Space

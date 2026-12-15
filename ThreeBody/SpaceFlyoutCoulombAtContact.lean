module

public import ThreeBody.SpaceFlyoutCoulombRatioFloor

/-! # Exact expansion identities at a collision of the pair -/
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

namespace Forward
variable (j : Forward M e D f)

open Detection (rho)
open Ejection (radialSpeed weight)
open BoundedPair (binding binding_pos)


lemma split_size (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    inertiaAt M f t = innerMass M * lengthAt f t ^ 2 + outerMass M*rho M f t^2 :=
  Flyout.kinetic_identity M _

lemma impact_size (M : Masses) (hz : lengthAt f t = 0) :
    inertiaAt M f t = outerMass M*rho M f t^2 := by
  rw [split_size,hz,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]

lemma impact_radius (M : Masses) (hz : lengthAt f t = 0) :
    radiusAt M f t = √(outerMass M)*rho M f t := by
  rw [radiusAt,impact_size M hz,Real.sqrt_mul (outer_pos M).le,
    Real.sqrt_sq (show 0 ≤ rho M f t from norm_nonneg _)]

include j

lemma impact_far (ht : 0 ≤ t) (hz : lengthAt f t = 0) : 0 < rho M f t := by
  have h := j.rad_pos ht
  rw [impact_radius M hz] at h
  exact pos_of_mul_pos_right h (Real.sqrt_nonneg _)

lemma impact_speed (ht : 0 ≤ t) (hz : lengthAt f t = 0) :
    dilationAt M f t = outerMass M*(radialSpeed M f t*rho M f t) := by
  have hr := j.impact_far ht hz
  have ha : 0 < separation (f t) := by
    have h := (abs_le.mp (Ejection.near_pair M (f t))).1
    change -lengthAt f t ≤ separation (f t)-rho M f t at h
    linarith only [h,hz,hr]
  let g := fun u => inertiaAt M f u - outerMass M*‖jacobi M f u‖^2
  have hm : IsLocalMin g t := by
    apply IsMinOn.isLocalMin (s:=univ) _ univ_mem
    intro u _
    change inertiaAt M f t - outerMass M*rho M f t^2 ≤
      inertiaAt M f u - outerMass M*rho M f u^2
    rw [impact_size M hz,sub_self,split_size,add_sub_cancel_right]
    exact mul_nonneg (inner_pos M).le (sq_nonneg _)
  have hy := Ejection.spectator_diff (j.physical ht) ha
  have hd := hm.hasDerivAt_eq_zero ((j.size_rate ht).sub
    (hy.hasDerivAt.norm_sq.const_mul (outerMass M)))
  have hs : radialSpeed M f t*rho M f t =
      ⟪jacobi M f t,deriv (jacobi M f) t⟫ := div_mul_cancel₀ _ hr.ne'
  rw [hs]
  linarith only [hd]

lemma impact_score (ht : 0 ≤ t) (hz : lengthAt f t = 0) :
    score M e f t =
      √(outerMass M) * ((outerMass M*radialSpeed M f t^2 - 2*e)*rho M f t) := by
  apply mul_right_cancel₀ (j.rad_pos ht).ne'
  rw [j.identity ht,j.impact_speed ht hz,impact_size M hz,impact_radius M hz]
  linear_combination -(outerMass M*radialSpeed M f t^2-2*e)*(rho M f t)^2 *
    Real.sq_sqrt (outer_pos M).le

end Forward

end Tidal.LongRange

end ThreeBody.Space

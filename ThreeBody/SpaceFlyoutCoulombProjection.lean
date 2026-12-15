module

public import ThreeBody.SpaceFlyoutCoulombAttraction

/-! # The tangential component is negligible in the exterior radial equation -/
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

lemma outward_pull (hy : 0 < ‖y‖) (γ : ℝ) :
    Early.outward y (γ • pull (-y)) = -γ/‖y‖^2 := by
  rw [Early.outward,pull,norm_neg,real_inner_smul_right,real_inner_smul_right,
    inner_neg_right,real_inner_self_eq_norm_sq]
  field_simp

lemma radial_error (M : Masses) (hp : 0 < rho M f t)
    (hx : lengthAt f t ≤ ℓ) (hr : 2*ℓ ≤ rho M f t) :
    |rho M f t^2 * Early.outward (jacobi M f t) (force M f t) + Detection.gravity M| ≤
      (16*ℓ*Detection.gravity M)/rho M f t := by
  have hy : 0 < ‖jacobi M f t‖ := hp
  have h₀ := (Early.projection _ _ hy).trans (exterior_error M hp hx hr)
  change |Early.outward (jacobi M f t)
    (force M f t - Detection.gravity M • pull (-jacobi M f t))| ≤
      Detection.gravity M * (16*ℓ/rho M f t^3) at h₀
  rw [show ∀ x z : E, Early.outward (jacobi M f t) (x-z) =
      Early.outward (jacobi M f t) x - Early.outward (jacobi M f t) z from
        fun x z => by rw [Early.outward,Early.outward,Early.outward,inner_sub_right,sub_div],
    outward_pull hy,show ‖jacobi M f t‖ = rho M f t from rfl] at h₀
  rw [show ∀ a : ℝ, rho M f t^2 * a + Detection.gravity M =
      rho M f t^2 * (a - -Detection.gravity M/rho M f t^2) from
        fun a => by field_simp; ring,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)).trans ?_
  apply le_of_eq
  field_simp

lemma tangent_identity (hp : 0 < rho M f t) :
    rho M f t^2 * (‖deriv (jacobi M f) t‖^2 - radialSpeed M f t^2) =
      ‖outerSpin M f t‖^2 := by
  change 0 < ‖jacobi M f t‖ at hp
  change ‖jacobi M f t‖^2 * _ = _
  rw [outerSpin,moment_norm,radialSpeed,Early.outward]
  field_simp

include j

lemma gravity_law :
    Tendsto (fun t => rho M f t^2 * Early.outward (jacobi M f t) (force M f t))
      atTop (𝓝 (-Detection.gravity M)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (j.outside.const_div_atTop (16*Ejection.scale M e*Detection.gravity M))
  filter_upwards [j.far,j.inner,j.outside.eventually
    (eventually_ge_atTop (2*Ejection.scale M e))] with t ht hi hh
  rw [Real.norm_eq_abs,sub_neg_eq_add]
  exact radial_error M ht.2.2 hi hh

lemma tangent :
    Tendsto (fun t => ‖outerSpin M f t‖^2/rho M f t) atTop (𝓝 0) := by
  obtain ⟨b,_,hb⟩ := j.angular
  refine squeeze_zero' ?_ ?_ (j.outside.const_div_atTop (b^2))
  · filter_upwards [j.far] with t ht
    exact div_nonneg (sq_nonneg _) ht.2.2.le
  filter_upwards [j.far,hb] with t ht hh
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh 2) ht.2.2.le

theorem radial_law :
    Tendsto (fun t => rho M f t^2 * radialAccel M f t) atTop (𝓝 (-Detection.gravity M)) := by
  have hl := j.tangent.add j.gravity_law
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [j.far] with t ht
  rw [radialAccel,mul_add,←mul_div_assoc,tangent_identity ht.2.2]
  rfl

end Remote

end Drifting

end Tidal.LongRange

end ThreeBody.Space

module

public import ThreeBody.SpaceFlyoutCoulombDriftMark

/-! # An integrable bound on the change of direction along parabolic escape -/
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

def sight (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  (rho M f t)⁻¹ • jacobi M f t

lemma unit_sight (hr : 0 < rho M f t) : ‖sight M f t‖ = 1 := by
  rw [sight,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
    show ‖jacobi M f t‖ = rho M f t from rfl,inv_mul_cancel₀ hr.ne']

lemma across_norm (hr : 0 < rho M f t) :
    ‖deriv (jacobi M f) t - radialSpeed M f t • sight M f t‖ =
      ‖outerSpin M f t‖ / rho M f t := by
  have hi : ⟪deriv (jacobi M f) t,sight M f t⟫ = radialSpeed M f t := by
    rw [sight,real_inner_smul_right,real_inner_comm,radialSpeed,Early.outward,div_eq_inv_mul]
    rfl
  refine (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hr.le)).mp ?_
  rw [norm_sub_sq_real,real_inner_smul_right,hi,norm_smul,unit_sight hr,mul_one,
    Real.norm_eq_abs,sq_abs,div_pow,←tangent_identity hr]
  field_simp
  ring

include j

lemma sight_deriv :
    ∀ᶠ t in atTop, HasDerivAt (sight M f)
      ((rho M f t)⁻¹ • (deriv (jacobi M f) t - radialSpeed M f t • sight M f t)) t := by
  filter_upwards [j.derivatives,j.far] with t ht h
  have hy := (Ejection.spectator_diff (j.law.laws _ h.1) h.2.1).hasDerivAt
  convert! (ht.2.1.inv ht.1.ne').smul hy using 1
  rw [sight,div_eq_mul_inv,←inv_pow,Pi.inv_apply]
  module

lemma sweep :
    ∀ᶠ t in atTop, ∃ x, HasDerivAt (sight M f) x t ∧
      ‖x‖ = ‖outerSpin M f t‖ / rho M f t^2 := by
  filter_upwards [j.sight_deriv,j.far] with t ht h
  refine ⟨_,ht,?_⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr h.2.2).le,across_norm h.2.2]
  ring

end Remote

end Drifting

end Tidal.LongRange

end ThreeBody.Space

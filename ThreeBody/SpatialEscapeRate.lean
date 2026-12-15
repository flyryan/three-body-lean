module

public import ThreeBody.SpatialEscapeCap

/-! # A monotone radial estimate through inner collisions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)

namespace Band
variable (hw : Band M L (f t))
include hw

lemma distance_rate (H : Physical M e f t) :
    HasDerivAt (rho M f) (radialSpeed M f t) t :=
  Newton.Transport.length_deriv (Ejection.spectator_diff H hw.far).hasDerivAt hw.radius

lemma speed_rate (H : Flight M e D f) (ht : t ∈ D) :
    HasDerivAt (radialSpeed M f) (radialAccel M f t) t := by
  have hr : 0 < ‖jacobi M f t‖ := hw.radius
  have hu := (Ejection.spectator_diff (H.laws t ht) hw.far).hasDerivAt
  have ha := Ejection.spectator_law H ht hw.far
  have hh := (hu.inner ℝ ha).div (Newton.Transport.length_deriv hu hr) hr.ne'
  convert! hh using 1
  rw [radialAccel,real_inner_self_eq_norm_sq]
  unfold radialSpeed Early.outward
  field_simp
  ring

lemma work_motion (H : Physical M e f t) :
    HasDerivAt (fun s => potential M (rho M f s) L)
      (-strength M (rho M f t) L * radialSpeed M f t) t := by
  obtain ⟨h₁,h₂,_⟩ := point_pos (light_pos M) (heavy_pos M) hw.nonneg hw.outside
  exact (work_rate h₁ h₂).comp t (hw.distance_rate H)

lemma bound_acceleration :
    -(Detection.gravity M * strength M (rho M f t) L) ≤ radialAccel M f t := by
  have hr : 0 < ‖jacobi M f t‖ := hw.radius
  have ha := (abs_le.mp ((Early.projection _ _ hr).trans hw.attraction)).1
  have hb : radialSpeed M f t ^ 2 ≤ ‖deriv (jacobi M f) t‖^2 := by
    simpa only [radialSpeed,sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Early.projection _ (deriv (jacobi M f) t) hr) 2
  exact ha.trans (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hb) hr.le))

lemma monotone_score (H : Flight M e D f) (ht : t ∈ D) (ht' : 0 ≤ radialSpeed M f t) :
    ∃ a : ℝ, HasDerivAt (score M L f) a t ∧ 0 ≤ a := by
  refine ⟨2*radialSpeed M f t *
    (radialAccel M f t+Detection.gravity M*strength M (rho M f t) L),?_,
    mul_nonneg (mul_nonneg two_pos.le ht') (neg_le_iff_add_nonneg.mp hw.bound_acceleration)⟩
  convert! ((hw.speed_rate H ht).pow 2).sub
    ((hw.work_motion (H.laws t ht)).const_mul (2*Detection.gravity M)) using 1
  norm_num
  ring

end Band

end Tidal.Endpoint

end ThreeBody.Space

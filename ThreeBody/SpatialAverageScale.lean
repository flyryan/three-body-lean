module

public import ThreeBody.SpatialAverageLevels

/-! # Estimates for the fixed-energy escape speeds -/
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
open Shooting.Inclined (Approach spatial_approach)
variable {D : Set ℝ} {Q V : Triple3} {f : ℝ → Triple3} {h : ℝ}
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (Layout Shot total)
open BoundedPair (binding binding_pos)
open Shooting.Tilt (axis axis_norm)
variable {A : Layout M} {H W d : E} {j l θ p : ℝ} {ξ : ℂ}
open Shooting.Inclined (volume pole)
open Shooting (planar)

variable (g : Shot A p H ξ D f)
include g

lemma small_exterior : A.outerBinding ≤ A.budget/4000 := by
  have hs := g.apart (le_refl 0)
  rw [g.run.position] at hs
  have hh := BoundedPair.binding_le M A.hd hs
  rw [show Detection.innerRadius A.points = A.a from A.inner_radius,mul_div_assoc] at hh
  rw [Layout.outerBinding,sub_le_iff_le_add]
  exact hh.trans (by rw [add_comm];exact add_le_add_left A.paid _)

lemma initial_scale (he : M.energyOf A.points (A.launch p H ξ) = e) :
    199/100*A.budget ≤ outerMass M*p^2-2*e ∧
      outerMass M*p^2-2*e ≤ 2001/1000*A.budget := by
  rw [←he,A.launch_energy g.bias]
  constructor
  · linarith only [A.surplus,A.outer_nonneg,A.transverse_budget g.small,A.bias_budget g.bias]
  linarith only [A.surplus,small_exterior g,
    mul_nonneg (inner_pos M).le (sq_nonneg ‖A.transverse ξ‖),
    mul_nonneg (outer_pos M).le (sq_nonneg ‖H‖)]

lemma speed_ratio (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) :
    31/32*p ≤ ‖W‖ ∧ ‖W‖ ≤ 33/32*p := by
  have hp := A.hb.trans_le g.fast
  have hh := le_of_tendsto ((hW.sub_const (p • axis)).norm)
    ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => g.course ht)
  have hy := (abs_le.mp ((abs_norm_sub_norm_le W (p • axis)).trans hh))
  rw [norm_smul_of_nonneg hp.le,axis_norm] at hy
  constructor <;> linarith only [hy.1,hy.2]

lemma correction_ratio (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) :
    93/100*(outerMass M*p^2) ≤ outerMass M*‖W‖^2 ∧
      outerMass M*‖W‖^2 ≤ 107/100*(outerMass M*p^2) := by
  have hp := A.hb.trans_le g.fast
  obtain ⟨hl,hu⟩ := speed_ratio g hW
  have hm := outer_pos M
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) hm.le,
      mul_nonneg hm.le (sq_nonneg p)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hm.le,
      mul_nonneg hm.le (sq_nonneg p)]

end Tidal.Average

end ThreeBody.Space

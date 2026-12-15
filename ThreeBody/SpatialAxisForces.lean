module

public import ThreeBody.SpatialAxisConservation

/-! # Both relative forces point inward in the symmetric family -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Isosceles
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n : ℕ}

open Flyout (innerMass outerMass inner_pos outer_pos)
open Detection (innerRadius outerRadius rho positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)
open Ejection.Line (pt flip)
open BoundedPair (lengthAt curve)

lemma radial_force (h : Symmetric (f t)) (M : Masses) :
    force M f t = (-(Detection.gravity M*(‖(f t).2.2-(f t).1‖^3)⁻¹)) • jacobi M f t := by
  have hf : Flyout.left M = 1 - Flyout.right M := by linarith only [Flyout.split M]
  rw [force,Flyout.offset_accel,pull,pull,equal_distances h,jacobi,Flyout.offset,pair,
    Detection.gravity,hf]
  module

lemma power (h : Symmetric (f t)) (ho : 0 < radialSpeed M f t) :
    ⟪force M f t,deriv (jacobi M f) t⟫ ≤ 0 := by
  rw [radialSpeed,Early.outward] at ho
  have hp : 0 < ⟪jacobi M f t,deriv (jacobi M f) t⟫ := by
    by_contra! hx
    exact ho.not_ge (div_nonpos_of_nonpos_of_nonneg hx (norm_nonneg _))
  rw [radial_force h,real_inner_smul_left]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (positive_gravity M).le (by positivity))) hp.le

lemma inward (h : Symmetric P) (M : Masses) :
    Early.outward (pair P) (Bounds.field M P) ≤ 0 := by
  rw [equal_force h,Early.outward,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (mul_pos M.grav M.h₁).le (by positivity))) (sq_nonneg _))
    (norm_nonneg _)

theorem slows (H : MaximalFlight M Q V D f) (hm : M.m₂ = M.m₃)
    (hq : Symmetric Q) (hv : Symmetric V) (ht : t ∈ D) (hp : 0 ≤ t)
    (ho : ∀ s ≥ 0, 0 < radialSpeed M f s) :
    ‖deriv (jacobi M f) t‖^2 ≤ ‖Flyout.offset M V‖^2 := by
  have h := increase (p₀:=fun s => -⟪deriv (jacobi M f) s,deriv (jacobi M f) s⟫) hp fun s hs => by
    have hd := H.flight.interval.Icc_subset H.flight.origin ht hs
    have hi := symmetric_flight H hm hq hv hd
    have hh := Ejection.spectator_law H.flight hd (far hi (H.flight.laws _ hd).apart)
    refine ⟨_,(hh.inner ℝ hh).neg,neg_nonneg.mpr ?_⟩
    rw [real_inner_comm (force M f s)]
    exact add_nonpos (power hi (ho _ hs.1)) (power hi (ho _ hs.1))
  rwa [neg_le_neg_iff,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    show deriv (jacobi M f) 0 = Flyout.offset M V from (Flyout.offset_deriv M H.velocity).deriv] at h

end Tidal.Isosceles

end ThreeBody.Space

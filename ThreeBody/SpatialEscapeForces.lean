module

public import ThreeBody.SpatialEscapeBand
public import ThreeBody.SpaceFlyoutEnergy

/-! # The same two endpoint distances control energy and acceleration -/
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
variable (hw : Band M L P)
include hw

lemma distances :
    left M/‖P.2.1-P.1‖ + right M/‖P.2.2-P.1‖ ≤ potential M (outerRadius M P) L ∧
    left M/‖P.2.1-P.1‖^2 + right M/‖P.2.2-P.1‖^2 ≤ strength M (outerRadius M P) L := by
  rw [norm_sub_rev P.2.1 P.1,norm_sub_rev P.2.2 P.1,Flyout.first,Flyout.second,
      neg_smul,←sub_eq_add_neg]
  exact both (left_pos M) (right_pos M) hw.small hw.outside

lemma attraction :
    ‖Flyout.offset M (M.accel P)‖ ≤ Detection.gravity M * strength M (outerRadius M P) L := by
  have hm := positive_gravity M
  change 0 < M.G*M.total at hm
  rw [Flyout.offset_accel,norm_smul,Real.norm_of_nonneg hm.le]
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (left_pos M).le,
    Real.norm_of_nonneg (right_pos M).le]
  obtain ⟨hs,ht⟩ := lt_min_iff.mp hw.far
  have hh := add_le_add
    (mul_le_mul_of_nonneg_left (Newton.Tight.pull_size hs le_rfl) (left_pos M).le)
    (mul_le_mul_of_nonneg_left (Newton.Tight.pull_size ht le_rfl) (right_pos M).le)
  exact (by simpa only [mul_one_div] using hh :
    left M * ‖pull (P.2.1-P.1)‖ + right M * ‖pull (P.2.2-P.1)‖ ≤
      left M/‖P.2.1-P.1‖^2+right M/‖P.2.2-P.1‖^2).trans hw.distances.2

lemma binding :
    M.binding P ≤ M.G*M.m₂*M.m₃/innerRadius P +
      outerMass M*Detection.gravity M*potential M (outerRadius M P) L := by
  have hi := mul_le_mul_of_nonneg_left hw.distances.1
    (mul_nonneg (outer_pos M).le (mul_pos M.grav M.total_pos).le)
  rw [←Flyout.weighted_identity] at hi
  unfold Masses.binding innerRadius Detection.gravity pair
  linarith only [hi]

end Band

end Tidal.Endpoint

end ThreeBody.Space

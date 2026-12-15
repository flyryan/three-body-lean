module

public import ThreeBody.SpatialKeplerPotentialRate

/-! # Distances from the escaping mass to the two members of the binary -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

open Flyout Newton.Transport
variable {m : Bounds M}

def center (M : Masses) (P : Triple3) := -Flyout.offset M P
def arc (M : Masses) (P : Triple3) (a : ℝ) := center M P + a • pair P
def remForce (M : Masses) (P : Triple3) (a : ℝ) :=
  residual (center M P) (a • pair P)
def remValue (M : Masses) (P : Triple3) (a : ℝ) :=
  defect (center M P) (a • pair P)

lemma arc_left (M : Masses) (P : Triple3) : arc M P (-right M) = P.2.1-P.1 := by
  unfold arc center Flyout.offset
  module

lemma arc_right (M : Masses) (P : Triple3) : arc M P (left M) = P.2.2-P.1 := by
  have h : left M = 1-right M := by linarith only [split M]
  rw [h]
  unfold arc center Flyout.offset pair
  module

lemma offset_bound (h : m.Zone P) (ha : |a| ≤ m.w) :
    ‖a • pair P‖ ≤ m.w*m.L := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul ha h.small (norm_nonneg _) m.weight.le

lemma arc_bound (h : m.Zone P) (ha : |a| ≤ m.w) :
    m.gap P + ‖a • pair P‖ ≤ ‖center M P‖ := by
  rw [center,norm_neg,Bounds.gap]
  linarith only [offset_bound h ha]

lemma arc_lower (h : m.Zone P) (ha : |a| ≤ m.w) : m.gap P ≤ ‖arc M P a‖ := by
  have h' := norm_sub_le (arc M P a) (a • pair P)
  rw [arc,add_sub_cancel_right] at h'
  exact le_of_add_le_add_right ((arc_bound h ha).trans h')

lemma mass_left (m : Bounds M) : |-right M| ≤ m.w := by
  rw [abs_neg,abs_of_pos (right_pos M)]
  exact m.coversC

lemma mass_right (m : Bounds M) : |left M| ≤ m.w := by
  rw [abs_of_pos (left_pos M)]
  exact m.coversB

lemma remValue_bound (h : m.Zone P) (ha : |a| ≤ m.w) :
    ‖remValue M P a‖ ≤ (m.w*m.L)^2/(m.gap P)^3 := by
  have he := arc_bound h ha
  exact (defect_bound (x:=center M P) (y:=a • pair P) h.outer
    ((le_add_of_nonneg_right (norm_nonneg _)).trans he) (arc_lower h ha)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (offset_bound h ha) 2)
      (pow_nonneg h.outer.le 3))

lemma remForce_bound (h : m.Zone P) (ha : |a| ≤ m.w) :
    ‖remForce M P a‖ ≤ 3*(m.w*m.L)^2/(m.gap P)^4 := by
  exact (near_remainder h.outer (arc_bound h ha)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (offset_bound h ha) 2) (by norm_num))
      (pow_nonneg h.outer.le 4))

end Tidal.Scattering

end ThreeBody.Space

module

public import ThreeBody.SpatialBurrauElliptic

/-! # Project the physical relative vector onto the limiting ellipse -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

variable {A L : E}

/-- In the final orbital plane, retain the first two coordinates and
correct the height. The third component of the unit normal need not be 1. -/
def flatten (A x : E) : E := x - (⟪A,x⟫/A 2) • Seven.vector 0 0 1

def radial (B x : E) : ℝ := ‖x‖ + ⟪B,x⟫
def rectum (A : E) : ℝ := ‖A‖^2/9
def point (A B x : E) : E :=
  (rectum A / radial B (flatten A x)) • flatten A x

lemma Elliptic.pole_ne (h : Elliptic A B) : A 2 ≠ 0 :=
  abs_pos.mp (lt_trans (by norm_num) h.pole)

lemma Elliptic.length_pos (h : Elliptic A B) : 0 < rectum A := by
  have ha : (1:ℝ)/5 < ‖A‖ := h.pole.trans_le (PiLp.norm_apply_le A 2)
  unfold rectum
  exact div_pos (sq_pos_of_pos (by linarith)) (by norm_num)

lemma radial_scaling (B x : E) (hs : 0 ≤ s) :
    radial B (s • x) = s * radial B x := by
  rw [radial,radial,norm_smul,Real.norm_of_nonneg hs,real_inner_smul_right,mul_add]

lemma Elliptic.radial_lower (h : Elliptic A B) (x : E) :
    3/1000 * ‖x‖ ≤ radial B x := by
  have hb := mul_le_mul_of_nonneg_right h.shape.le (norm_nonneg x)
  unfold radial
  linarith only [hb,(abs_le.mp (abs_real_inner_le_norm B x)).1]

lemma Elliptic.radial_pos (h : Elliptic A B) (hx : x ≠ 0) : 0 < radial B x :=
  (mul_pos (by norm_num) (norm_pos_iff.mpr hx)).trans_le (h.radial_lower x)

lemma flat_part (A x : E) : flatten A x 0 = x 0 ∧ flatten A x 1 = x 1 := by
  simp [flatten,Seven.vector]

lemma Elliptic.flat_perp (h : Elliptic A B) (x : E) : ⟪A,flatten A x⟫ = 0 := by
  have he : ⟪A,Seven.vector 0 0 1⟫ = A 2 := by simp [dot3,Seven.vector]
  rw [flatten,inner_sub_right,real_inner_smul_right,he,div_mul_cancel₀ _ h.pole_ne,sub_self]

theorem Elliptic.point_mem (h : Elliptic A B) (hx : flatten A x ≠ 0) :
    point A B x ∈ locus A B := by
  have hp := h.radial_pos hx
  constructor
  · rw [point,real_inner_smul_right,h.flat_perp,mul_zero]
  change radial B _ = rectum A
  rw [point,radial_scaling _ _ (div_pos h.length_pos hp).le,div_mul_cancel₀ _ hp.ne']

lemma Elliptic.same_height (h : Elliptic A B)
    (hx : ⟪A,x⟫ = 0) (hy : ⟪A,y⟫ = 0) (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) :
    x = y := by
  rw [dot3,h₀,h₁] at hx
  rw [dot3] at hy
  have h₂ : x 2 = y 2 := mul_left_cancel₀ h.pole_ne (by linarith only [hx,hy])
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

end Burrau

end ThreeBody.Space

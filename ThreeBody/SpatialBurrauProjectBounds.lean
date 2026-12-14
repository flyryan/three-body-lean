module

public import ThreeBody.SpatialBurrauProjection

/-! # Distance from a trial vector to a point on the limiting ellipse -/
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

lemma radial_lipschitz (h : Elliptic A B) (x y : E) :
    |radial B x-radial B y| ≤ 2*‖x-y‖ := by
  unfold radial
  rw [add_sub_add_comm,←inner_sub_right]
  apply (abs_add_le _ _).trans
  have hB := (abs_real_inner_le_norm B (x-y)).trans
    (mul_le_mul_of_nonneg_right h.shape.le (norm_nonneg _))
  linarith only [hB,abs_norm_sub_norm_le x y,norm_nonneg (x-y)]

lemma Elliptic.flat_gap (h : Elliptic A B) (x : E) :
    ‖flatten A x-x‖ ≤ 5*|⟪A,x⟫| := by
  have hu : ‖Seven.vector 0 0 1‖ = 1 := by
    have hh := norm3 (Seven.vector 0 0 1)
    have hn := norm_nonneg (Seven.vector 0 0 1)
    unfold Seven.vector at hh hn ⊢
    simp at hh
    exact hh.resolve_right (by linarith only [hn])
  rw [flatten,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,hu,mul_one,
    Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr h.pole_ne)]
  linarith only [mul_le_mul_of_nonneg_left h.pole.le (abs_nonneg ⟪A,x⟫)]

lemma Elliptic.point_gap (h : Elliptic A B) (hx : flatten A x ≠ 0) :
    ‖point A B x-flatten A x‖ ≤ 334*|rectum A-radial B (flatten A x)| := by
  have hp := h.radial_pos hx
  unfold point
  rw [show ∀ a : ℝ, a • flatten A x - flatten A x = (a-1) • flatten A x from
      fun a => by rw [sub_smul,one_smul], norm_smul,Real.norm_eq_abs,div_sub_one hp.ne',abs_div,abs_of_pos hp]
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  have hy := h.radial_lower (flatten A x)
  have hh : ‖flatten A x‖ ≤ 334*radial B (flatten A x) := by
    linarith only [hy,hp]
  linarith only [mul_le_mul_of_nonneg_left hh
    (abs_nonneg (rectum A-radial B (flatten A x)))]

end Burrau

end ThreeBody.Space

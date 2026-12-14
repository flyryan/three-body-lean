module

public import ThreeBody.SpatialBurrauAxis

/-! # A nonvanishing discriminant for the two possible crossing angles -/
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

namespace Anomaly
variable {u v : ℝ → E} {N : E}

def a₀ (N x y : E) := ⟪N,cosPart x y⟫
def b₀ (N x y : E) := ⟪N,sinPart x y⟫
def c₀ (N x y : E) := ⟪N,ecc x y⟫

/-- Squared transverse speed in eccentric anomaly at a bearing crossing. -/
def discr (a b c : ℝ) := a^2+b^2-c^2

lemma Bound.discr_id (h : Bound x y) (N : E) :
    discr (a₀ N x y) (b₀ N x y) (c₀ N x y) =
      (scale x y/9)^2 * ‖⟪N,x⟫ • y-⟪N,y⟫ • x‖^2 := by
  rw [discr,a₀,b₀,c₀,h.translate,norm_sub_sq_real,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,real_inner_comm x y]
  rw [cosPart,sinPart,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right]
  have hp := h.pos
  field_simp
  linear_combination -‖x‖ * ⟪N,x⟫^2 * scale x y^2 * h.energy_id

lemma Bound.safety (h : Bound x y) (hl : 0 < horiz L L) :
    (1/16:ℝ)^2 ≤ discr (a₀ (axis L) x y) (b₀ (axis L) x y) (c₀ (axis L) x y) := by
  rw [h.discr_id]
  have hh := pow_le_pow_left₀ (by norm_num) h.rotation 2
  rw [sq_abs] at hh
  have hk := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 69/20/9)
    (div_le_div_of_nonneg_right h.scale_lower (by norm_num)) 2
  exact le_trans (by norm_num)
    (mul_le_mul hk (hh.trans (axis_cross hl x y)) (by positivity) (by positivity))

end Anomaly

end Burrau

end ThreeBody.Space

module

public import ThreeBody.SpatialEscapeThreshold

/-! # Strict monotonicity and scaling of the optimizing equation -/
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

lemma stretch_pos (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hn : b*r < R) : 0 < stretch a b R r := by
  have h₁ := sub_pos.mpr hn
  have h₂ := mul_pos ha hr
  have h₃ := mul_pos hb hr
  apply mul_pos (mul_pos ha hb)
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos h₁)
    (pow_lt_pow_left₀ (by linarith only [h₂,h₃] : R-b*r < R+a*r) h₁.le two_ne_zero))

lemma stretch_lt (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hl : r < L)
    (hn : b*L < R) : stretch a b R r < stretch a b R L := by
  have h₁ := sub_pos.mpr hn
  have h₂ := mul_lt_mul_of_pos_left hl hb
  have h₃ := mul_lt_mul_of_pos_left hl ha
  have h₄ := (point_pos ha hb hr.le (h₂.trans hn)).2.1
  apply mul_lt_mul_of_pos_left _ (mul_pos ha hb)
  apply sub_lt_sub
  · exact one_div_lt_one_div_of_lt (sq_pos_of_pos h₁)
      (pow_lt_pow_left₀ (by linarith only [h₂] : R-b*L < R-b*r) h₁.le two_ne_zero)
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos h₄)
    (pow_lt_pow_left₀ (by linarith only [h₃] : R+a*r < R+a*L) h₄.le two_ne_zero)

theorem marginal_lt (hr : 0 < r) (hl : r < L) (hn : heavy M*L < R) :
    marginal M R r < marginal M R L := by
  have hx := stretch_lt (light_pos M) (heavy_pos M) hr hl hn
  have hp := stretch_pos (light_pos M) (heavy_pos M) hr
    ((mul_lt_mul_of_pos_left hl (heavy_pos M)).trans hn)
  have hh := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hl hr.le two_ne_zero) (scale_pos M)
  exact (mul_lt_mul_of_pos_right hh hp).trans_le
    (mul_le_mul_of_nonneg_left hx.le (mul_nonneg (scale_pos M).le (sq_nonneg _)))

lemma marginal_scale (hx : 0 < R) (M : Masses) (s : ℝ) :
    marginal M R (s*R) = marginal M 1 s := by
  unfold marginal stretch
  rw [show R-heavy M*(s*R) = (1-heavy M*s)*R by ring,
    show R+light M*(s*R) = (1+light M*s)*R by ring]
  simp only [mul_pow,div_eq_mul_inv,mul_inv]
  field_simp

end Tidal.Endpoint

end ThreeBody.Space

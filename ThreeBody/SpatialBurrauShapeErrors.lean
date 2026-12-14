module

public import ThreeBody.SpatialBurrauProjectBounds

/-! # Convert orbital element errors to a spatial distance -/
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

lemma cross_xy (h : 1/6 ≤ |det x y|) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra! hn
  norm_num [det,hn.1,hn.2] at h

lemma flatten_ne (A : E) (h : x 0 ≠ 0 ∨ x 1 ≠ 0) : flatten A x ≠ 0 := by
  intro he
  rw [←(flat_part A x).1,←(flat_part A x).2,he] at h
  simp at h

lemma delta_rectum (ha : ‖A‖ ≤ 6) (hc : ‖C‖ ≤ 6) (h : ‖A-C‖ ≤ d) :
    |rectum A-rectum C| ≤ 2*d := by
  have hf : |‖A‖-‖C‖| ≤ d := (abs_norm_sub_norm_le _ _).trans h
  have hn := (norm_nonneg _).trans h
  unfold rectum
  rw [←sub_div,abs_div,sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖A‖+‖C‖),
    abs_of_pos (by norm_num : (0:ℝ)<9)]
  linarith only [mul_le_mul (add_le_add ha hc) hf (abs_nonneg _) (by norm_num),hn]

lemma shape_errors (hx : 0 < ‖x‖) (hr : ‖x‖ ≤ 2)
    (hn : ‖A‖ ≤ 6) (hm : ‖moment x y‖ ≤ 6)
    (ha : ‖A-moment x y‖ ≤ d) (hb : ‖B-ecc x y‖ ≤ d) :
    |⟪A,x⟫| ≤ 2*d ∧ |rectum A-radial B x| ≤ 4*d := by
  have hv (a b : E) (h : ‖a-b‖ ≤ d) :
      |⟪a,x⟫-⟪b,x⟫| ≤ 2*d := by
    rw [←inner_sub_left,mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul h hr (norm_nonneg _) ((norm_nonneg _).trans h))
  have he := hv A (moment x y) ha
  rw [(moment_perp _ _).1,sub_zero] at he
  refine ⟨he,?_⟩
  have hk := abs_sub_le (rectum A) (rectum (moment x y)) (radial B x)
  have hz : |rectum (moment x y)-radial B x| ≤ 2*d := by
    rw [rectum,←on_conic hx,radial,add_sub_add_left_eq_sub,abs_sub_comm]
    exact hv _ _ hb
  linarith only [hk,hz,delta_rectum hn hm ha]

theorem Elliptic.distance (h : Elliptic A B) (hx : flatten A x ≠ 0)
    (hp : |⟪A,x⟫| ≤ 2*d) (hr : |rectum A-radial B x| ≤ 4*d) :
    ‖point A B x-x‖ ≤ 8100*d := by
  have hf : ‖flatten A x-x‖ ≤ 10*d := by linarith only [h.flat_gap x,hp]
  have hz := abs_sub_le (rectum A) (radial B x) (radial B (flatten A x))
  have hk := radial_lipschitz h x (flatten A x)
  rw [norm_sub_rev] at hk
  have he := norm_sub_le_norm_sub_add_norm_sub (point A B x) (flatten A x) x
  linarith only [hf,hz,hk,he,hr,h.point_gap hx,abs_nonneg ⟪A,x⟫,hp]

end Burrau

end ThreeBody.Space

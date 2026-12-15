module

public import ThreeBody.SpaceFlyoutLinkControl

/-! # Linear and bilinear secant estimates for the regularized rates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open RadialPhase (instant outside)
open Tilt (mass base normal axis initial)
variable {p q : ℝ} {f' : ℝ → Triple3} {D' : Set ℝ} {α' : ℝ → ℝ}

variable {z₁ z₂ : Point} {z₃ z₄ : ℝ → Point} {δ X : ℝ}

open Newton.Ribbon.Sec (Bound)

lemma cross_bound {x' y' : E} {A B' D' K : ℝ} (h : Bound X A D' x x')
    (g : Bound X B' K y y') :
    Bound X (A*B') (D'*B'+A*K) (moment x y) (moment x' y') := by
  refine ⟨(moment_le _ _).trans (mul_le_mul h.left g.left (norm_nonneg _) h.pos),
    (moment_le _ _).trans (mul_le_mul h.right g.right (norm_nonneg _) h.pos),?_⟩
  have he : moment x y - moment x' y' = moment (x-x') y + moment x' (y-y') := by
    ext i
    fin_cases i <;> simp [moment] <;> ring
  rw [he,add_mul,mul_right_comm D',mul_assoc A]
  exact (norm_add_le _ _).trans (add_le_add ((moment_le _ _).trans
    (mul_le_mul h.rise g.left (norm_nonneg _) ((norm_nonneg _).trans h.rise)))
    ((moment_le _ _).trans (mul_le_mul h.right g.rise (norm_nonneg _) h.pos)))

namespace Near
variable (H : Near b δ z₁ z₂)
include H

lemma drift_v : ‖z₁.dv-z₂.dv‖ ≤ 21/b^2*scale b δ := by
  have hb := H.high
  apply (H.radius.smul H.far).rise.trans
  apply mul_le_mul_of_nonneg_right _ H.amplitude.le
  field_simp
  norm_num

lemma drift_w : ‖z₁.dw-z₂.dw‖ ≤ 30/b^3*scale b δ := by
  unfold Point.dw
  rw [sq,sq]
  have hb := H.high
  apply ((H.radius.mul H.radius).smul H.tidal).rise.trans
  apply mul_le_mul_of_nonneg_right _ H.amplitude.le
  field_simp
  norm_num

lemma drift_j : ‖z₁.dj-z₂.dj‖ ≤ 30/b^3*scale b δ := by
  have hb := H.high
  apply (H.radius.smul (cross_bound H.position H.tidal)).rise.trans
  apply mul_le_mul_of_nonneg_right _ H.amplitude.le
  field_simp
  norm_num

lemma drift_h : |z₁.dh-z₂.dh| ≤ 26/b^3*scale b δ := by
  have hb := H.high
  apply (H.impulse.innerProd H.tidal).rise.trans
  apply mul_le_mul_of_nonneg_right _ H.amplitude.le
  field_simp
  norm_num

lemma small_h : |z₁.dh| ≤ 3/b^3 := by
  have hb := H.high
  apply (H.impulse.innerProd H.tidal).left.trans
  field_simp
  norm_num

lemma drift_core : ‖z₁.dO-z₂.dO‖ ≤ 70/b^3*scale b δ := by
  have hb := H.high
  have hx := (H.position.innerProd H.impulse).smul H.tidal
  have hy := (H.position.innerProd H.tidal).smul H.impulse
  apply (hx.add hy).rise.trans
  apply mul_le_mul_of_nonneg_right _ H.amplitude.le
  field_simp
  norm_num

end Near

end Slow

end Shooting
end Tidal

end ThreeBody.Space

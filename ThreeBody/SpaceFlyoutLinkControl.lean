module

public import ThreeBody.SpaceFlyoutLinkSeparation

/-! # Converting oscillator bounds to positions and both force differences -/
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

namespace Near
variable (H : Near b δ z₁ z₂)
include H

lemma position : Bound (scale b δ) (11/10) 1 z₁.x z₂.x := by
  refine ⟨H.first.short,H.second.short,?_⟩
  have hi : (2*z₁.h) • (z₁.x-z₂.x) = z₁.o-z₂.o + (2:ℝ) • (z₁.a-z₂.a) -
      (2*(z₁.h-z₂.h)) • z₂.x := by
    unfold Point.o;module
  have hb := norm_sub_le (z₁.o-z₂.o+(2:ℝ) • (z₁.a-z₂.a)) ((2*(z₁.h-z₂.h)) • z₂.x)
  rw [←hi,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (show 2*z₁.h ≤ 0 by linarith only [H.first.energy.2]),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  have he := norm_add_le (z₁.o-z₂.o) ((2:ℝ) • (z₁.a-z₂.a))
  rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he
  have hx : ‖z₂.x‖ ≤ 11/10 := H.second.short
  linarith only [hb,he,H.position_rate,H.eccentricity,H.ample,H.pos,
    mul_le_mul H.temperature hx (norm_nonneg _) (by have := H.pos;positivity),
    mul_le_mul_of_nonneg_right H.first.energy.2 (norm_nonneg (z₁.x-z₂.x))]

lemma radius : Bound (scale b δ) (11/10) 1 z₁.r z₂.r := H.position.length

lemma tidal : Bound (scale b δ) ((11/5)/b^3) (20/b^3) z₁.F z₂.F := by
  refine ⟨H.first.tidal,H.second.tidal,?_⟩
  have hm : 11/10 ≤ (2:ℝ) := by norm_num
  have h := mixed_change (a:=1/2) H.high Tilt.axis_norm (H.position.left.trans hm)
    (H.position.right.trans hm) H.first.high H.second.high (by constructor <;> norm_num)
  have hb := H.high
  apply h.trans
  have ht := add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left H.position.rise (by norm_num : (0:ℝ) ≤ 2)) (pow_pos hb 3).le)
    (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left H.position.right
      (by norm_num : (0:ℝ) ≤ 6)) H.displacement (norm_nonneg _) (by norm_num)) (pow_pos hb 4).le)
  apply ht.trans
  have hx := H.amplitude
  field_simp
  linarith only [hx]

lemma far : Bound (scale b δ) (3/b^2) (16/b^2) z₁.G z₂.G := by
  refine ⟨H.first.gravity,H.second.gravity,?_⟩
  have hm : 11/10 ≤ (2:ℝ) := by norm_num
  have hb := H.high
  refine (far_change hb Tilt.axis_norm (H.position.left.trans hm)
    (H.position.right.trans hm) H.first.high H.second.high).trans ?_
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add H.displacement (div_le_div_of_nonneg_right H.position.rise (by norm_num : (0:ℝ) ≤ 2)))
      (by norm_num : (0:ℝ) ≤ 6)) (pow_pos hb 3).le).trans
  have hx := H.amplitude
  field_simp
  linarith only [hx,H.floor,mul_le_mul_of_nonneg_right H.floor hx.le]

end Near

end Slow

end Shooting
end Tidal

end ThreeBody.Space

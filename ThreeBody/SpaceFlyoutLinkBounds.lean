module

public import ThreeBody.SpaceFlyoutLinkTangent

/-! # Control of changes in eccentricity and outer position -/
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

lemma rotation_rate (z : Point) :
    z.da = z.dh • z.x - (1/2:ℝ) • z.dO := by
  unfold Point.da reaction Point.dh Point.dO ripple
  module

namespace Near
variable (H : Near b δ z₁ z₂)
include H

lemma drift_a : ‖z₁.da-z₂.da‖ ≤ 70/b^3*scale b δ := by
  rw [rotation_rate,rotation_rate,sub_sub_sub_comm,←smul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)]
  have hd := (H.impulse.innerProd H.tidal).smul H.position
  apply (add_le_add hd.rise (mul_le_mul_of_nonneg_left H.drift_core
    (by norm_num : (0:ℝ) ≤ 1/2))).trans
  rw [←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ H.amplitude.le
  have hb := H.high
  field_simp
  norm_num

lemma drift_y (hq : 1 ≤ q) (hv : ‖z₂.v‖ ≤ 21/10*q) :
    ‖z₁.dy-z₂.dy‖ ≤ 58/25*q*scale b δ := by
  have hh : z₁.dy-z₂.dy = z₁.r • (z₁.v-z₂.v)+(z₁.r-z₂.r) • z₂.v := by
    rw [Point.dy,Point.dy,smul_sub,sub_smul]
    abel
  rw [hh]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg z₁.r_nonneg,norm_smul]
  have ha := H.amplitude
  apply (add_le_add (mul_le_mul H.first.short H.velocity (norm_nonneg _) (by norm_num))
    (mul_le_mul H.radius.rise hv (norm_nonneg _) (by positivity))).trans
  linarith only [mul_le_mul_of_nonneg_right hq ha.le]

lemma outer_heat : ‖z₁.dv-z₂.dv‖ ≤ δ/400 := by
  apply H.drift_v.trans
  have hb := H.high
  have hd := H.pos
  unfold scale
  field_simp
  linarith only [H.floor]

lemma spin_rate : ‖z₁.dj-z₂.dj‖ ≤ (6/5)*δ/b^2 := by
  exact H.drift_j.trans_eq (by have := H.high; unfold scale; field_simp;ring)

lemma heat_rate : |z₁.dh-z₂.dh| ≤ 26/25*δ/b^2 := by
  exact H.drift_h.trans_eq (by have := H.high; unfold scale; field_simp)

end Near

end Slow

end Shooting
end Tidal

end ThreeBody.Space

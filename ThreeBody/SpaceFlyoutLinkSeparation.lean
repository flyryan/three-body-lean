module

public import ThreeBody.SpaceFlyoutLinkRecord
public import ThreeBody.SpaceNewtonSecPair

/-! # A coercive comparison energy with no secular growth from the central force -/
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

def scale (b δ : ℝ) := (b/25)*δ
def reserve (b δ : ℝ) := (9/500)*δ - 3*δ/b
def metric (z₁ z₂ : Point) :=
  ‖z₁.o-z₂.o‖^2 - 2*z₁.h*‖z₁.w-z₂.w‖^2 + 36*‖z₁.a-z₂.a‖^2

/-- Bounds to be closed by continuity. The coefficient of the
velocity difference depends only on the first orbit. -/
structure Close (b δ : ℝ) (z₁ z₂ : Point) : Prop where
  harmonic : metric z₁ z₂ ≤ (27/10*scale b δ)^2
  heat : |z₁.h-z₂.h| ≤ reserve b δ
  velocity : ‖z₁.v-z₂.v‖ ≤ 1/5*scale b δ
  displacement : ‖z₁.y-z₂.y‖ ≤ 13/5*b*scale b δ

structure Near (b δ : ℝ) (z₁ z₂ : Point) : Prop extends Close b δ z₁ z₂ where
  pos : 0 < δ
  first : Band b z₁
  second : Band b z₂

namespace Near
variable (H : Near b δ z₁ z₂)
include H

lemma floor : 480 ≤ b := H.first.floor
lemma high : 0 < b := lt_of_lt_of_le (by norm_num) H.floor
lemma amplitude : 0 < scale b δ := mul_pos (by have := H.high; positivity) H.pos
lemma ample : 96/5*δ ≤ scale b δ :=
  mul_le_mul_of_nonneg_right (by linarith only [H.floor]) H.pos.le

lemma position_rate : ‖z₁.o-z₂.o‖ ≤ 27/10*scale b δ := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) H.amplitude.le)
  apply le_trans _ H.harmonic
  unfold metric
  linarith only [mul_nonpos_of_nonpos_of_nonneg
    (show z₁.h ≤ 0 by linarith only [H.first.energy.2]) (sq_nonneg ‖z₁.w-z₂.w‖),
    sq_nonneg ‖z₁.a-z₂.a‖]

lemma impulse : Bound (scale b δ) (11/10) (7/5) z₁.w z₂.w := by
  refine ⟨H.first.moderate,H.second.moderate,?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) H.amplitude.le)
  have hh := H.harmonic
  unfold metric at hh
  linarith only [hh,sq_nonneg ‖z₁.o-z₂.o‖,sq_nonneg ‖z₁.a-z₂.a‖,sq_nonneg (scale b δ),
    mul_le_mul_of_nonneg_right H.first.energy.2 (sq_nonneg ‖z₁.w-z₂.w‖)]

lemma eccentricity : ‖z₁.a-z₂.a‖ ≤ 9/20*scale b δ := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) H.amplitude.le)
  have hh := H.harmonic
  unfold metric at hh
  linarith only [hh,sq_nonneg ‖z₁.o-z₂.o‖,mul_nonpos_of_nonpos_of_nonneg
    (show z₁.h ≤ 0 by linarith only [H.first.energy.2]) (sq_nonneg ‖z₁.w-z₂.w‖)]

lemma temperature : |z₁.h-z₂.h| ≤ 9/500*δ :=
  H.heat.trans (sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) H.pos.le) H.high.le))

end Near

end Slow

end Shooting
end Tidal

end ThreeBody.Space

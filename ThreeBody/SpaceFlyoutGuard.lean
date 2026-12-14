module

public import ThreeBody.SpaceFlyoutSpinFloor

/-! # A scale-covariant trial radius for the binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

def innerRadius (P : Triple3) := ‖pair P‖
def outerRadius (M : Masses) (P : Triple3) := ‖Flyout.offset M P‖
def attraction (M : Masses) := M.G*M.m₁
def gravity (M : Masses) := M.G*M.total

lemma positive_attraction (M : Masses) : 0 < attraction M := mul_pos M.grav M.h₁
lemma positive_gravity (M : Masses) : 0 < gravity M := mul_pos M.grav M.total_pos

/-- This is polynomial in the state. Its sign detects negative inner
energy at positive inner separation without computing a square root. -/
def binding (M : Masses) (P Z : Triple3) :=
  4*(gm M)^2 - innerRadius P ^ 2 * ‖pair Z‖^4

/-- The trial radius uses only the instantaneous state and masses. -/
def length (M : Masses) (P Z : Triple3) :=
  16 * (gm M)^2 * innerRadius P / binding M P Z

lemma factor (M : Masses) (P Z : Triple3) :
    binding M P Z = (2*gm M-innerRadius P*‖pair Z‖^2) *
      (2*gm M+innerRadius P*‖pair Z‖^2) := by unfold binding; ring

lemma factor_pos (M : Masses) (P Z : Triple3) :
    0 < 2*gm M + innerRadius P*‖pair Z‖^2 := by
  have := gm_pos M
  have hn : 0 ≤ innerRadius P := norm_nonneg _
  positivity

lemma bound_iff (hr : 0 < innerRadius P) :
    0 < binding M P Z ↔ specific M P Z < 0 := by
  rw [factor, mul_pos_iff_of_pos_right (factor_pos M P Z), specific,sub_neg,
    lt_div_iff₀ (show 0 < ‖pair P‖ from hr)]
  unfold innerRadius
  constructor <;> intro h <;> linarith only [h]

lemma length_pos (hr : 0 < innerRadius P) (hb : 0 < binding M P Z) :
    0 < length M P Z := by
  have := gm_pos M
  unfold length
  positivity

lemma product (hr : 0 < innerRadius P) (hb : 0 < binding M P Z) :
    (-specific M P Z) * length M P Z =
      8*(gm M)^2 / (2*gm M + innerRadius P*‖pair Z‖^2) := by
  have hy := factor_pos M P Z
  change -(‖pair Z‖^2/2-gm M/innerRadius P)*_ = _
  rw [length,eq_div_iff hy.ne',mul_right_comm,← mul_div_assoc,div_eq_iff hb.ne',factor]
  field_simp
  ring

lemma product_bounds (hr : 0 < innerRadius P) (hb : 0 < binding M P Z) :
    2*gm M ≤ (-specific M P Z)*length M P Z ∧
      (-specific M P Z)*length M P Z ≤ 4*gm M := by
  have hx := (mul_pos_iff_of_pos_right (factor_pos M P Z)).mp
    (show 0 < (2*gm M-innerRadius P*‖pair Z‖^2) *
      (2*gm M+innerRadius P*‖pair Z‖^2) by rwa [← factor])
  have hp := gm_pos M
  rw [product hr hb]
  constructor
  · rw [le_div_iff₀ (factor_pos M P Z)]
    linarith only [mul_pos hp hx]
  rw [div_le_iff₀ (factor_pos M P Z)]
  linarith only [mul_nonneg hp.le (mul_nonneg hr.le (sq_nonneg ‖pair Z‖))]

/-- Unsquared conditions used to build the comparison. They will also
follow from six strict polynomial inequalities on the original data. -/
structure Guard (M : Masses) (P Z : Triple3) : Prop where
  regular : 0 < innerRadius P
  bound : 0 < binding M P Z
  distance : 2*length M P Z < outerRadius M P
  outward : 0 < Flyout.speed M P Z
  kinetic : 16*gravity M < 3*(Flyout.speed M P Z)^2 * outerRadius M P
  work : 32*(attraction M)^2*(length M P Z)^3 <
    gm M * (Flyout.speed M P Z)^2 * (outerRadius M P)^4
  torque : 36*(attraction M)^2*(length M P Z)^4 <
    ‖spin P Z‖^2 * (Flyout.speed M P Z)^2 * (outerRadius M P)^4

lemma Guard.size (h : Guard M P Z) : 0 < length M P Z := length_pos h.regular h.bound
lemma Guard.far (h : Guard M P Z) : 0 < outerRadius M P :=
  lt_trans (mul_pos (by norm_num) h.size) h.distance

end Detection

end Tidal

end ThreeBody.Space

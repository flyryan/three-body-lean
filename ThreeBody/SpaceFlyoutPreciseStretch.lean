module

public import ThreeBody.SpaceFlyoutPreciseField

/-! # A uniform tidal estimate with a radial weight -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Precise
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

open Tidal.Shooting.Moments
open Tidal.RadialPhase (reaction vector)
def modelField : E := (9/5:ℝ) • axis - base

lemma project_base : ⟪base,axis⟫ = 3/5 := by norm_num [base,axis,dot3]

lemma align (hr : 0 ≤ r) (hy : ‖y-axis‖ ≤ 1/10000000)
    (hn : ‖y‖ = 1) :
    |⟪x,y⟫ - 3/5*r| ≤ ‖x-r • base‖ + r/10^7 := by
  have h := abs_real_inner_le_norm (x-r • base) y
  have v := abs_real_inner_le_norm base (y-axis)
  rw [hn,mul_one,inner_sub_left,real_inner_smul_left] at h
  rw [base_norm,one_mul,inner_sub_right,project_base] at v
  rw [show ⟪x,y⟫ - 3/5*r = (⟪x,y⟫ - r*⟪base,y⟫) + r*(⟪base,y⟫ - 3/5) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hr]
  exact add_le_add h ((mul_le_mul_of_nonneg_left (v.trans hy) hr).trans (le_of_eq (by ring)))

lemma directional (hr : 0 ≤ r) (hx : ‖x‖ = r) (hy : ‖y-axis‖ ≤ 1/10000000)
    (hn : ‖y‖ = 1) (hm : |a-3| ≤ 1/40000) (hg : |b-1| ≤ 1/100000) :
    ‖(a*⟪x,y⟫) • y - b • x - r • modelField‖ ≤
      4*‖x-r • base‖ + (36/10^6)*r := by
  have hl : |a*⟪x,y⟫ - 9/5*r| ≤ (1/40000)*r+3*(‖x-r • base‖ + r/10^7) := by
    have ht := abs_real_inner_le_norm x y
    rw [hx,hn,mul_one] at ht
    rw [show a*⟪x,y⟫ - 9/5*r = (a-3)*⟪x,y⟫ + 3*(⟪x,y⟫-3/5*r) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact add_le_add (mul_le_mul hm ht (abs_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_left (align hr hy hn) (by norm_num))
  rw [show (a*⟪x,y⟫) • y - b • x - r • modelField =
    ((a*⟪x,y⟫ - 9/5*r) • y + (9/5*r) • (y-axis)) -
      ((b-1) • x + (x-r • base)) by unfold modelField;module]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
  rw [norm_smul,Real.norm_eq_abs,hn,mul_one,norm_smul_of_nonneg (by positivity),
      norm_smul,Real.norm_eq_abs,hx]
  linarith only [hl,mul_le_mul_of_nonneg_left hy hr,mul_le_mul_of_nonneg_right hg hr,hr]

variable (g : Trial p k D f)
include g

lemma shape (ht : 0 ≤ t) : ‖stretch (f t) - lengthAt f t • modelField‖ ≤
    4*‖pair (f t)-lengthAt f t • base‖ + (36/10^6)*lengthAt f t := by
  have hd := g.tail.apart ht
  have hh := model hd (extent g ht) (g.short ht)
  rw [decompose hd (far g ht)]
  exact directional (norm_nonneg _) rfl (close_axis g ht) (face_norm (far g ht))
     hh.tidal (mean_near hh)

lemma stretch_size (ht : 0 ≤ t) : ‖stretch (f t)‖ ≤ 3*lengthAt f t := by
  have hl := extent g ht
  have hh : 0 < size (f t) := far g ht
  have hc := g.tail.positive ht
  rw [stretch,norm_smul_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left
    (RadialPhase.field_estimate mass hc (g.tail.clear ht)) (by positivity)).trans
  change size (f t)^3 * (2*(1*1)*lengthAt f t / (size (f t)-2)^3) ≤ _
  have hp : size (f t) ≤ (101/100)*(size (f t)-2) := by
    change 500 ≤ size (f t) at hl
    linarith only [hl]
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  have hp' := pow_le_pow_left₀ hh.le hp 3
  rw [←mul_div_assoc,div_le_iff₀ (pow_pos (show 0 < size (f t)-2 from hc) _)]
  linarith only [mul_le_mul_of_nonneg_right hp' hr,mul_nonneg hr
    (pow_pos (show 0 < size (f t)-2 from hc) 3).le]

lemma stretch_close (hk : |k| ≤ 1/100000) (ht : 0 ≤ t) :
    ‖stretch (f t)-lengthAt f t • modelField‖ ≤ 14/100000 := by
  linarith only [shape g ht,close_base g hk ht,g.short ht]

lemma stretch_radial (hk : |k| ≤ 1/100000) (ht : 0 ≤ t) :
    |pairing f t| * ‖stretch (f t)-lengthAt f t • modelField‖ ≤ (22/100000)*lengthAt f t := by
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  linarith only [mul_le_mul_of_nonneg_left (shape g ht) (abs_nonneg (pairing f t)),
    close_weighted g hk ht,mul_le_mul_of_nonneg_right (g.radial ht) hr,hr]

end Tidal.Shooting.Precise

end ThreeBody.Space

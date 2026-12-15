module

public import ThreeBody.SpaceFlyoutPreciseGeometry

/-! # The normalized force factor beyond range 30000 -/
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
lemma late_factor (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (he : d ≤ 1/2800000000)
    (hx : k^2 ≤ 4*d) (hl : a^2 = 1+d+k) (hr : b^2 = 1+d-k) :
    |factorQ a b - 3| ≤ 7/10^9 := by
  have hu : a*b ≤ 1+d := by linarith only [hl,hr,sq_nonneg (a-b)]
  have hv : 1-d ≤ a*b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hl,hr]
    linarith only [hx]
  have hs : a^2+b^2 ≤ 2+2/2800000000 := by linarith
  have hj : 2 ≤ a^2+b^2 := by linarith
  have h₁ : 1-1/2800000000 ≤ a*b := by linarith only [he,hv]
  have h₂ : a*b ≤ 1+1/2800000000 := by linarith only [he,hu]
  have h₃ : 1 ≤ (a+b)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hl,hr,hv]
  have h₄ : (a+b)/2 ≤ 1+1/2800000000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hl,hr,hu,he]
  have hm := mul_le_mul (pow_le_pow_left₀ (by norm_num) h₁ 3)
    h₃ (by norm_num) (by positivity)
  have hn := mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 3)
    h₄ (by positivity) (by norm_num)
  rw [factorQ,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> linarith only [hs,hj,h₁,h₂,hm,hn]

lemma late_model (hi : 0 < separation P) (hr : 30000 ≤ size P) (hx : ‖pair P‖ ≤ 11/10) :
    |factorQ (plus P) (minus P)-3| ≤ 7/10^9 := by
  have hR : 0 < size P := by linarith
  have hl : 0 < ‖P.2.1-P.1‖ := (lt_min_iff.mp hi).1
  have hu : 0 < ‖P.2.2-P.1‖ := (lt_min_iff.mp hi).2
  apply late_factor (d:=‖pair P‖^2/(4*size P^2)) (k:=quad P/size P^2)
    (by unfold plus;positivity) (by unfold minus;positivity) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) hr 2,
      pow_le_pow_left₀ (norm_nonneg _) hx 2]
  · have hq : (quad P)^2 ≤ (‖pair P‖*size P)^2 := by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    field_simp
    linarith only [hq]
  · rw [plus,div_pow,plus_sq]
    field_simp
  rw [minus,div_pow,minus_sq]
  field_simp

end Tidal.Shooting.Precise

end ThreeBody.Space

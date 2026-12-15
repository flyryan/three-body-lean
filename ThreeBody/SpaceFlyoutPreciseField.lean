module

public import ThreeBody.SpaceFlyoutPreciseImpulse

/-! # A quadratic cancellation in the radial part of the tide -/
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
def meanCube (a b : ℝ) := ((a^3)⁻¹+(b^3)⁻¹)/2

lemma mean_near (h : Sides a b) : |meanCube a b-1| ≤ 1/100000 := by
  have hp := h.pos
  have hq := h.pos'
  have he : meanCube a b = (a^2+b^2-a*b)*((a+b)/2)/(a*b)^3 := by
    rw [meanCube];field_simp;ring
  have hw : a^2+b^2-a*b ∈ Icc (1-1/800000:ℝ) (1+3/800000) :=
    ⟨by linarith only [h.big,h.product.2],by linarith only [h.small,h.product.1]⟩
  have hl := mul_le_mul hw.1 h.average.1 (by norm_num) ((by norm_num : (0:ℝ)≤1-1/800000).trans hw.1)
  have hh := mul_le_mul hw.2 h.average.2 (by positivity) (by norm_num)
  rw [he,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> linarith only [hl,hh,pow_le_pow_left₀ (by norm_num) h.product.1 3,
    pow_le_pow_left₀ (by positivity) h.product.2 3]

def stretch (P : Triple3) : E := size P^3 • Bounds.field mass P

lemma decompose (hi : 0 < separation P) (hr : 0 < size P) :
    stretch P =
      (factorQ (plus P) (minus P) * ⟪pair P,face (Flyout.offset mass P)⟫) •
        face (Flyout.offset mass P) - meanCube (plus P) (minus P) • pair P := by
  have hl : 0 < ‖P.2.1-P.1‖ := (lt_min_iff.mp hi).1
  have hu : 0 < ‖P.2.2-P.1‖ := (lt_min_iff.mp hi).2
  have he : ‖P.2.1-P.1‖^2 - ‖P.2.2-P.1‖^2 = 2 * quad P := by
    rw [plus_sq,minus_sq];ring
  let y := Flyout.offset mass P
  let j := (‖P.2.1-P.1‖^3)⁻¹
  let k := (‖P.2.2-P.1‖^3)⁻¹
  have h₁ : (k-j)*size P^3 =
      factorQ (plus P) (minus P) * ⟪pair P,face y⟫ * (size P)⁻¹ := by
    have hh := factor_identity hl hu hr he 1
    rw [one_mul] at hh
    rw [show (k-j)*size P^3 = _ from hh,face,real_inner_smul_right,
      plus,minus,quad,show ‖y‖ = size P from rfl]
    unfold y; ring
  have h₂ : (j+k)*size P^3/2 = meanCube (plus P) (minus P) := by
    unfold j k meanCube plus minus
    field_simp
  rw [stretch,←tide_eq,Slow.tide,Slow.combine,show (1:ℝ)/2-1 = -(1/2) by norm_num,pull,pull,
    left_node,right_node]
  change size P^3 • (j • (P.2.1-P.1)- k • (P.2.2-P.1)) =
    (factorQ (plus P) (minus P) * ⟪pair P,face y⟫) • ((size P)⁻¹ • y) -
    meanCube (plus P) (minus P) • pair P
  rw [←h₂,smul_smul (factorQ _ _ * _),←h₁,←left_node,←right_node]
  unfold node y
  module

end Tidal.Shooting.Precise

end ThreeBody.Space

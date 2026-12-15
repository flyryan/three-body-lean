module

public import ThreeBody.SpaceFlyoutPreciseDeep

/-! # From signed spin to separation with a uniform error for all passes -/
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
open _root_.ThreeBody.Space.Tidal.Shooting.Steps

lemma quadratic (hs : Peri h b r) :
    |b| ≤ 2*√r ∧ 2*√r ≤ |b|+|b|^3 := by
  have he := Real.sq_sqrt hs.short.1
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [he,hs.range.1]
  apply le_of_sq_le_sq _ (by positivity)
  have hh : |b|^4 = b^4 := by
    rw [show 4 = 2*2 by decide,pow_mul,sq_abs,pow_mul]
  have h₂ := sq_abs b
  have ha := pow_nonneg (abs_nonneg b) 6
  linarith only [he,hs.correction.2,hh,h₂,ha,show 0 ≤ b^4 by positivity]

lemma reserve_bound (hr : 30000 ≤ R) : |reserve R| ≤ 1/10^9 := by
  have hc := cruise_pos
  have h : 0 < R := by linarith
  have h₁ : 0 ≤ 1-2/cruise^2/R := by
    rw [sub_nonneg,div_le_iff₀ h]
    unfold cruise
    linarith only [hr]
  have hz : 1-2/cruise^2/R ≤ 1 := sub_le_self _ (by positivity)
  unfold reserve
  rw [abs_of_nonneg (by positivity),←mul_div_assoc,div_le_iff₀ (by positivity)]
  have hv : 9/20/cruise*(1-2/cruise^2/R) ≤ 9/20/cruise * 1 :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  unfold cruise at hv ⊢
  linarith only [hv,pow_le_pow_left₀ (by norm_num) hr 2]

include F in
lemma small_mu (H : Focus p k) (hn : district n) : |measure n p k| ≤ 1/10^6 := by
  have h₁ := abs_le.mp (spin_location F H hn)
  have h₂ := abs_le.mp (reserve_bound (show 30000 ≤ center n by
    linarith only [district_lower hn]))
  have h₃ := abs_le.mp H.small
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

def margin : ℝ := 91/10^17
def score (k : ℝ) (n : ℕ) : ℝ := |k-estimate n|

namespace Signal
variable (H : Signal p)
include H

theorem approximate (hk : k ∈ zone) (hn : district n) :
    |2*√(lengthAt F.f (F.date n))-score k n| ≤ margin := by
  have hl := H.signed hk hn
  have hc := pow_le_pow_left₀ (abs_nonneg _) (small_mu F (H.focus hk) hn) 3
  rw [F.measure_eq] at hl hc
  have ha := abs_le.mp ((abs_abs_sub_abs_le _ _).trans hl)
  have hr := quadratic (F.peri n)
  unfold score margin
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hr.1,hr.2,hc]
end Signal

end Tidal.Shooting.Precise

end ThreeBody.Space

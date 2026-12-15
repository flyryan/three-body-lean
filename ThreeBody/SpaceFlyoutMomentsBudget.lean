module

public import ThreeBody.SpaceFlyoutMomentsPrimitives

/-! # Error in angular impulse as a function of the instantaneous distance ratio -/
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
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
variable {u W γ : ℝ}

/-- γ is any upper bound on the quotient p/R for the remaining tail. -/
def budget (γ : ℝ) := 1/4000 + (8/5)*γ^2

lemma budget_pos (γ : ℝ) : 0 < budget γ := by unfold budget; positivity

lemma correction (hp : 1 ≤ p) (hr : 500 ≤ R) (hu : |u-p| ≤ 61/10000)
    (ha : |a| ≤ 3) (hb : |b| ≤ 1) (hd : |d-a| ≤ 1/5000000000)
    (hg : p ≤ γ*R) :
    |adjustment p R u a b d| ≤ 12/100000 + 13*γ^2 := by
  have hp' := zero_lt_one.trans_le hp
  have hr' : 0 < R := by linarith
  have ho : 0 ≤ u := by linarith only [hp,(abs_le.mp hu).1]
  have hc : u ≤ 101/100*p := by linarith only [hp,(abs_le.mp hu).2]
  have h₁ : |3*(u-p)*a/R| ≤ 11/100000 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos hr',abs_of_pos (by norm_num : (0:ℝ)<3),
      div_le_iff₀ hr']
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤3))
      ha (abs_nonneg _) (by norm_num)
    linarith only [hh,hr]
  have h₂ : |3*p*(d-a)/R| ≤ (6/10000000000)*γ := by
    rw [abs_div,abs_mul,abs_of_pos hr',abs_of_pos (by positivity : (0:ℝ)<3*p),div_le_iff₀ hr']
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 3*p by positivity),hg]
  have h₃ : |12*p*u*b/R^2| ≤ (1212/100)*γ^2 := by
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 12*p*u),
      abs_of_nonneg (sq_nonneg R),div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 12*p*u by positivity),
      mul_le_mul_of_nonneg_left hc hp'.le,pow_le_pow_left₀ hp'.le hg 2]
  rw [adjustment,sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  apply (add_le_add (abs_add_le _ _) h₃).trans
  rw [abs_neg]
  linarith only [h₁,h₂,sq_nonneg (γ-1),sq_nonneg γ]

lemma combined (hu : |W*R^3-36/25*r^2| ≤ 16/100000)
    (hv : |adjustRate p R u - 1| ≤ 61/1000000) (hc : |c| ≤ 7/100000)
    (ha : |adjustment p R u a b d| ≤ 12/100000 + 13*γ^2) :
    |totalError p R u r W a b d c| ≤ budget γ := by
  rw [totalError,budget,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv
  obtain ⟨h₅,h₆⟩ := abs_le.mp hc
  obtain ⟨h₇,h₈⟩ := abs_le.mp ha
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,sq_nonneg γ]

end Tidal.Shooting.Moments

end ThreeBody.Space

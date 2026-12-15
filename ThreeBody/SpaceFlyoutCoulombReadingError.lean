module

public import ThreeBody.SpaceFlyoutCoulombGaps

/-! # Error in the quadratic subtraction with inexact dates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

variable {σ y₀ r₀ p₁ p₂ : ℝ → ℝ} {K H₀ : ℝ}

namespace Sample
variable (sam : Sample p p₁ σ K)
include sam

lemma log_ratio :
    Tendsto (fun t => Real.log (σ t)/Real.log t) atTop (𝓝 1) := by
  have ht := (sam.ratio.log one_ne_zero).div_atTop Real.tendsto_log_atTop
  have hi := ht.add_const 1
  rw [zero_add] at hi
  apply hi.congr'
  filter_upwards [sam.clock.eventually (eventually_gt_atTop (0:ℝ)),
    eventually_gt_atTop (1:ℝ)] with t ht hu
  have hv := Real.log_pos hu
  rw [Real.log_div ht.ne' (zero_lt_one.trans hu).ne',sub_div,div_self hv.ne',sub_add_cancel]

lemma radius_ratio (hp : Quadratic p a) :
    Tendsto (fun t => √(p (σ t))/t) atTop (𝓝 (√a)) := by
  unfold Quadratic at hp
  have hl := (hp.comp sam.clock).sqrt.mul sam.ratio
  rw [mul_one] at hl
  apply hl.congr'
  filter_upwards [sam.clock.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  simp only [Function.comp_apply]
  rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq ht.le]
  field_simp

lemma residual (hp : Quadratic p a) :
    ∃ b ≥ 0, ∀ᶠ t in atTop, |(p₁ t - a*t^2) - (p (σ t) - a*σ t^2)| ≤ b*t := by
  have hh := sam.radius_ratio hp
  refine ⟨K*(2+√a)+3 * |a| * K,by have hk := sam.pos; positivity,?_⟩
  filter_upwards [sam.noise,sam.time,eventually_gt_atTop (1:ℝ),
    hh.eventually_lt_const (lt_add_one _),sam.ratio.eventually_lt_const
      (one_lt_two : (1:ℝ)<2),sam.clock.eventually (eventually_gt_atTop (0:ℝ))]
    with t hn hs ht hr hx hy
  have h₁ := zero_lt_one.trans ht
  have he : 1 + √(p (σ t)) ≤ (2+√a)*t := by
    linarith only [(div_lt_iff₀ h₁).mp hr,ht]
  have h₂ : |σ t + t| ≤ 3*t := by
    rw [abs_of_pos (add_pos hy h₁)]
    linarith only [(div_lt_iff₀ h₁).mp hx]
  rw [show p₁ t - a*t^2 - (p (σ t) - a*σ t^2) =
    p₁ t - p (σ t) + a*(σ t-t)*(σ t+t) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (hn.trans (mul_le_mul_of_nonneg_left he sam.pos))
    (mul_le_mul (mul_le_mul_of_nonneg_left hs (abs_nonneg a))
      h₂ (abs_nonneg _) (mul_nonneg (abs_nonneg _) sam.pos))).trans ?_
  exact le_of_eq (by ring)

lemma log_error (hp : Quadratic p a) :
    Tendsto (fun t => ((p₁ t - a*t^2) - (p (σ t) - a*σ t^2))/(2*t*Real.log t))
      atTop (𝓝 0) := by
  obtain ⟨b,_,hh⟩ := sam.residual hp
  apply squeeze_zero_norm' _ (Real.tendsto_log_atTop.const_div_atTop (b/2))
  filter_upwards [hh,eventually_gt_atTop (1:ℝ)] with t ht hp
  have hl := Real.log_pos hp
  have hu := zero_lt_one.trans hp
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 2*t*Real.log t by positivity)]
  apply (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 2*t*Real.log t)).trans
  exact le_of_eq (by field_simp)

end Sample

end Inertia

end Tidal.LongRange

end ThreeBody.Space

module

public import ThreeBody.SpaceFlyoutCoulombReadout

/-! # Scalar observations with clock uncertainty and measurement error -/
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

/-- A late observation at t may use any time within K, in either direction.
The additive error budget scales like the square root of the signal, so this
covers bounded absolute error in the radius and in the inertia itself.
No continuity, independence, monotonicity or random-noise assumption. -/
structure Sample (p p₁ σ : ℝ → ℝ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  time : ∀ᶠ t in atTop, |σ t-t| ≤ K
  noise : ∀ᶠ t in atTop, |p₁ t - p (σ t)| ≤ K*(1+√(p (σ t)))

namespace Sample

lemma of_error (hk : 0 ≤ K) (hs : ∀ᶠ t in atTop, |σ t-t| ≤ K)
    (h : ∀ᶠ t in atTop, |p₁ t-p (σ t)| ≤ K) :
    Sample p p₁ σ K := by
  refine ⟨hk,hs,?_⟩
  filter_upwards [h] with t ht
  exact ht.trans (le_mul_of_one_le_right hk (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

lemma square_error (ha : 0 ≤ a) (hb : |b - √a| ≤ K) :
    |b^2-a| ≤ (K^2+2*K)*(1+√a) := by
  have hk := (abs_nonneg _).trans hb
  have he : |b+√a| ≤ K+2*√a := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg a],by linarith⟩
  have hx : b^2-a = (b-√a)*(b+√a) := by nlinarith [Real.sq_sqrt ha]
  rw [hx,abs_mul]
  exact (mul_le_mul hb he (abs_nonneg _) hk).trans (by
    nlinarith only [hk,mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg a)])

lemma of_radius (hk : 0 ≤ K) (hp : ∀ᶠ t in atTop, 0 ≤ p (σ t))
    (hs : ∀ᶠ t in atTop, |σ t-t| ≤ K)
    (h : ∀ᶠ t in atTop, |r₀ t - √(p (σ t))| ≤ K) :
    Sample p (fun t => r₀ t ^ 2) σ (K^2+2*K) :=
  ⟨by positivity,hs.mono fun _ ht => ht.trans (by nlinarith),
    (hp.and h).mono fun _ ht => square_error ht.1 ht.2⟩

variable (sam : Sample p p₁ σ K)
include sam

lemma clock : Tendsto σ atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [sam.time,eventually_ge_atTop (a+K)] with t ht hh
  linarith only [(abs_le.mp ht).1,hh]

lemma ratio : Tendsto (fun t => σ t/t) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_id (α:=ℝ)).const_div_atTop K)
  filter_upwards [sam.time,eventually_gt_atTop (0:ℝ)] with t ht hp
  rw [Real.norm_eq_abs,show σ t/t-1 = (σ t-t)/t by field_simp,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right ht hp.le

lemma upper (a : ℝ) : ∀ᶠ t in atTop, p (σ t) ≤ a → p₁ t ≤ a + K*(1+√a) := by
  filter_upwards [sam.noise] with t ht
  intro hq
  have hz := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) sam.pos
  linarith only [hz,hq,(abs_le.mp ht).2]

lemma lower (a : ℝ) : ∀ᶠ t in atTop, p₁ t ≤ a → p (σ t) ≤ max 0 (2*a+2*K+K^2) := by
  filter_upwards [sam.noise] with t ht
  intro hq
  rcases le_total 0 (p (σ t)) with hp|hp
  · apply le_max_of_le_right
    nlinarith only [hq,(abs_le.mp ht).1,Real.sq_sqrt hp,sq_nonneg (K-√(p (σ t)))]
  exact le_max_of_le_left hp

end Sample

end Inertia

end Tidal.LongRange

end ThreeBody.Space

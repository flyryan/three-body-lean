module

public import ThreeBody.SpaceFlyoutCoulombRecoveredWave

/-! # A scalar chart for two-sided collision asymptotics -/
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
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
/-- ρ is a gap and ν is its signed radial pairing.
The residual ψ has a finite limit even when ν' diverges. -/
structure Arc (κ α τ : ℝ) (ρ ν ψ : ℝ → ℝ) : Prop where
  mu : 0 < κ
  length : Tendsto ρ (𝓝[≠] τ) (𝓝 0)
  pairing_limit : Tendsto ν (𝓝[≠] τ) (𝓝 0)
  regular : Tendsto ψ (𝓝[≠] τ) (𝓝 α)
  gap : ∀ᶠ t in 𝓝[≠] τ, 0 < ρ t
  moving : ∀ᶠ t in 𝓝[≠] τ, ν t ≠ 0
  dr : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt ρ (ν t/ρ t) t
  dw : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt ν (κ/ρ t + ψ t) t

def massTerm (κ : ℝ) (ρ ν : ℝ → ℝ) (t : ℝ) :=
  (ν t^2-2*κ*ρ t)/ρ t^2

def clockTerm (κ τ : ℝ) (ρ ν : ℝ → ℝ) (t : ℝ) :=
  (ρ t*ν t-3*κ*(t-τ))/(ρ t^2*ν t)

lemma nearby (τ : ℝ) : Tendsto (fun t => t-τ) (𝓝[≠] τ) (𝓝 0) := by
  have hh : Tendsto (fun t => t-τ) (𝓝 τ) (𝓝 (τ-τ)) := continuousAt_id.sub continuousAt_const
  rw [sub_self] at hh
  exact hh.mono_left nhdsWithin_le_nhds

namespace Arc
variable (j : Arc κ α τ ρ ν ψ)
include j


lemma mass_identity :
    ∀ᶠ t in 𝓝[≠] τ, ν t^2 = 2*κ*ρ t + massTerm κ ρ ν t * ρ t^2 := by
  filter_upwards [j.gap] with t ht
  rw [massTerm,div_mul_cancel₀ _ (pow_pos ht _).ne',add_sub_cancel]

lemma mass_rate :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ν u^2-2*κ*ρ u) (2*ν t*ψ t) t := by
  filter_upwards [j.dr,j.dw,j.gap] with t ht hu hp
  convert! (hu.pow 2).sub (ht.const_mul (2*κ)) using 1
  norm_num
  field_simp
  ring

lemma square_rate :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ρ u^2) (2*ν t) t := by
  filter_upwards [j.dr,j.gap] with t ht hp
  convert! ht.pow 2 using 1
  norm_num
  field_simp

theorem mass_limit : Tendsto (massTerm κ ρ ν) (𝓝[≠] τ) (𝓝 α) := by
  refine HasDerivAt.lhopital_zero_nhdsNE j.mass_rate j.square_rate
    (j.moving.mono fun _ hv => mul_ne_zero two_ne_zero hv) ?_ ?_ ?_
  · simpa using (j.pairing_limit.pow 2).sub (j.length.const_mul (2*κ))
  · simpa using j.length.pow 2
  apply j.regular.congr'
  filter_upwards [j.moving] with t ht
  field_simp

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space

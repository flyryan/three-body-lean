module

public import ThreeBody.SpaceFlyoutCoulombImpactDouble

/-! # Universal physical time ratios at a binary collision -/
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
namespace Arc
variable (j : Arc κ α τ ρ ν ψ)
include j

lemma clock_speed :
    Tendsto (fun t => ρ t*ν t/(t-τ)) (𝓝[≠] τ) (𝓝 (3*κ)) := by
  have hp := j.mu
  have hh := j.corrected.eventually (lt_mem_nhds zero_lt_one)
  have h := j.corrected.inv₀ one_ne_zero |>.const_mul (3*κ)
  rw [inv_one,mul_one] at h
  apply h.congr'
  filter_upwards [j.tick,hh,eventually_mem_nhdsWithin] with t ht h0 hu
  have hne := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp
  linarith only [ht]

lemma relative_speed :
    Tendsto (fun t => (t-τ)*ν t/ρ t^2) (𝓝[≠] τ) (𝓝 (2/3)) := by
  have hp := j.mu
  have h := (j.first_clock.mul j.clock_speed)
  rw [show 2/(9*κ)*(3*κ)=2/3 by field_simp; ring] at h
  apply h.congr'
  filter_upwards [j.gap,eventually_mem_nhdsWithin] with t ht hu
  have hne := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp

lemma second_small :
    Tendsto (fun t => ρ t^2/(t-τ)) (𝓝[≠] τ) (𝓝 0) := by
  refine HasDerivAt.lhopital_zero_nhdsNE j.square_rate
    (Eventually.of_forall fun t => (hasDerivAt_id' t).sub_const τ)
    (Eventually.of_forall fun _ => one_ne_zero) ?_ (nearby τ) ?_
  · simpa using j.length.pow 2
  simpa using j.pairing_limit.const_mul 2

lemma first_small :
    Tendsto (fun t => (t-τ)/ρ t) (𝓝[≠] τ) (𝓝 0) := by
  have h := j.pairing_limit.div j.clock_speed (mul_pos (by norm_num) j.mu).ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [j.gap,j.moving] with t ht hv
  rw [Pi.div_apply,div_div_eq_mul_div]
  field_simp

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space

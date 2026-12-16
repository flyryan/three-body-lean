module

public import ThreeBody.SpaceFlyoutCoulombImpactPowerRate

/-! # Integration at arbitrary monomial weights in radius and physical time -/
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
namespace Arc
variable (j : Arc κ α τ ρ ν ψ)
include j


lemma time_weight_rate (n : ℕ) :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun s => ρ s^n*(s-τ))
      (ρ t^n*(n*((t-τ)*ν t/ρ t^2)+1)) t := by
  filter_upwards [j.gap,j.dr] with t ht hh
  convert! (hh.pow n).mul ((hasDerivAt_id' t).sub_const τ) using 1
  cases n with
  | zero => norm_num
  | succ n =>
    simp only [Nat.succ_sub_one,Pi.pow_apply,pow_succ]
    field_simp

theorem integrate_weight (n : ℕ) (hz : Tendsto p (𝓝[≠] τ) (𝓝 0))
    (hd : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt p (q t) t)
    (ha : Tendsto (fun t => q t/ρ t^n) (𝓝[≠] τ) (𝓝 a)) :
    Tendsto (fun t => p t/(ρ t^n*(t-τ))) (𝓝[≠] τ) (𝓝 (a/((n:ℝ)*(2/3)+1))) := by
  have h := (j.relative_speed.const_mul (n:ℝ)).add_const 1
  have hp : 0 < (n:ℝ)*(2/3)+1 := by positivity
  refine HasDerivAt.lhopital_zero_nhdsNE hd (j.time_weight_rate n) ?_ hz ?_ ?_
  · filter_upwards [j.gap,h.eventually (lt_mem_nhds hp)] with t ht hu
    exact mul_ne_zero (pow_ne_zero _ ht.ne') (ne_of_gt hu)
  · simpa using (j.length.pow n).mul (nearby τ)
  apply (ha.div h hp.ne').congr'
  filter_upwards with t
  simp only [Pi.div_apply,div_eq_mul_inv,mul_inv]
  ring

theorem weighted_impulse (n : ℕ) (hz : Tendsto p (𝓝[≠] τ) (𝓝 0))
    (hd : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt p (q t) t)
    (ha : Tendsto (fun t => q t/((t-τ)*ν t*ρ t^n)) (𝓝[≠] τ) (𝓝 a)) :
    Tendsto (fun t => p t/(ρ t^(n+2)*(t-τ))) (𝓝[≠] τ) (𝓝 (2*a/(2*n+7))) := by
  have hh : Tendsto (fun t => q t/ρ t^(n+2)) (𝓝[≠] τ) (𝓝 (a*(2/3))) := by
    apply (ha.mul j.relative_speed).congr'
    filter_upwards [j.gap,j.moving,self_mem_nhdsWithin] with t ht hu hv
    have h₀ := sub_ne_zero.mpr (show t≠τ from hv)
    rw [pow_add]
    field_simp
  convert! j.integrate_weight (n+2) hz hd hh using 2
  push_cast
  field_simp
  ring

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space

module

public import ThreeBody.SpaceFlyoutCoulombImpactOneTilt

/-! # Integration against mixed time and distance weights -/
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


lemma mixed_rule (n m : ℕ) : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
    (fun v => ρ v^n*(v-τ)^(m+1))
    (ρ t^n*(t-τ)^m*(n*((t-τ)*ν t/ρ t^2)+m+1)) t := by
  filter_upwards [j.time_weight_rate n] with t ht
  have hd := ht.mul (((hasDerivAt_id' t).sub_const τ).pow m)
  rw [show (fun v => ρ v^n*(v-τ)^(m+1)) = fun v => ρ v^n*(v-τ)*(v-τ)^m by
    funext v; rw [pow_succ']; ring]
  convert! hd using 1
  cases m with
  | zero => norm_num
  | succ m => simp only [Pi.pow_apply,Nat.succ_sub_one,pow_succ,Nat.cast_succ]; ring

theorem integrate_mixed (n m : ℕ) (hz : Tendsto p (𝓝[≠] τ) (𝓝 0))
    (hd : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt p (q t) t)
    (ha : Tendsto (fun t => q t/(ρ t^n*(t-τ)^m)) (𝓝[≠] τ) (𝓝 a)) :
    Tendsto (fun t => p t/(ρ t^n*(t-τ)^(m+1))) (𝓝[≠] τ)
      (𝓝 (a/((n:ℝ)*(2/3)+m+1))) := by
  have h := ((j.relative_speed.const_mul (n:ℝ)).add_const (m:ℝ)).add_const 1
  have hp : 0 < (n:ℝ)*(2/3)+m+1 := by positivity
  refine HasDerivAt.lhopital_zero_nhdsNE hd (j.mixed_rule n m) ?_ hz ?_ ?_
  · filter_upwards [j.gap,self_mem_nhdsWithin,h.eventually (lt_mem_nhds hp)] with t ht hw hu
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht.ne')
      (pow_ne_zero _ (sub_ne_zero.mpr hw))) (ne_of_gt hu)
  · simpa using (j.length.pow n).mul ((nearby τ).pow (m+1))
  apply (ha.div h hp.ne').congr'
  filter_upwards with t
  simp only [Pi.div_apply,div_eq_mul_inv,mul_inv]
  ring

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space

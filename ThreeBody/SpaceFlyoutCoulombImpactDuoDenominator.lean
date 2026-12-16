module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoResponse

/-! # Freezing the exterior radius in a difference of multipole moments -/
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
open Flyout (left right)
open Multipole

lemma toLead0 (hp : Tendsto p (𝓝[≠] τ) (𝓝 a)) : Lead 0 (chart p τ) a := by
  simpa only [Lead,chart,pow_zero,div_one,Function.comp_def] using hp.comp (cube_punctured τ)

lemma Diff.div_common (h : Diff τ n p q a)
    (hk : Diff τ n p₁ q₁ 0) (hp : Tendsto p (𝓝[≠] τ) (𝓝 b))
    (hl : Tendsto p₁ (𝓝[≠] τ) (𝓝 c)) (hr : Tendsto q₁ (𝓝[≠] τ) (𝓝 c))
    (hc : c ≠ 0) : Diff τ n (fun t => p t / p₁ t) (fun t => q t / q₁ t) (a/c) := by
  have ht := hk.reciprocal hl hr hc hc
  have hh := h.mul (j:=n) ht (toLead0 hp) (toLead0 (tendsto_const_nhds.div hr hc))
    (Nat.add_zero _) (Nat.zero_add _)
  simpa only [neg_zero,zero_div,zero_mul,mul_zero,add_zero,div_eq_mul_inv,one_mul] using hh

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l

lemma freeze (h : Diff τ n p q a) (hp : Tendsto p (𝓝[≠] τ) (𝓝 b))
    (m : ℕ) (hn : n≤9) : Diff τ n
      (fun t => p t * (reach M f τ/reach M f t)^(m+1))
      (fun t => q t * (reach N f' τ/reach N f' t)^(m+1)) a := by
  have hd := l.first_large.power (toLead0 l.j.large_limit) (toLead0 l.k.large_limit) m
  rw [Nat.zero_mul,Nat.add_zero] at hd
  have hr := l.k.large_limit
  rw [←l.initial_large] at hr
  have hh := (h.div_common (hd.zero hn) hp (l.j.large_limit.pow (m+1))
    (hr.pow (m+1)) (pow_pos l.j.large_pos _).ne').scale (largeAxis M f τ^(m+1))
  rw [mul_div_cancel₀ _ (pow_pos l.j.large_pos _).ne'] at hh
  apply hh.eq
  · filter_upwards with t
    rw [largeAxis,largeAxis,div_pow,div_pow,div_pow]
    have hA := A0_pos M
    rw [←mul_div_assoc,mul_comm _ (p t),mul_div_assoc,div_div_div_cancel_right₀ (pow_pos hA (m+1)).ne']
  filter_upwards with t
  rw [l.initial_large,largeAxis,largeAxis,div_pow,div_pow,div_pow]
  have hA := A0_pos N
  rw [←mul_div_assoc,mul_comm _ (q t),mul_div_assoc,div_div_div_cancel_right₀ (pow_pos hA (m+1)).ne']

lemma monopole : Diff τ 9 (C0 M f) (C0 N f') 0 := by
  have hr := l.k.large_limit
  rw [←l.initial_large] at hr
  have hh := l.first_large.reciprocal l.j.large_limit hr l.j.large_pos.ne' l.j.large_pos.ne'
  unfold C0
  simpa only [largeAxis,one_div,inv_div,neg_zero,zero_div] using hh

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space

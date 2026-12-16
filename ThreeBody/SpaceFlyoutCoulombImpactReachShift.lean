module

public import ThreeBody.SpaceFlyoutCoulombImpactTimeSight

/-! # Replacing the two spectator radii by a common value -/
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

namespace Twin
variable (l : Twin M e D f d D' f' w τ)
include l

lemma reach_aligned : reach M f τ=reach M f' τ := l.gram.nx

lemma power_small (n : ℕ) :
    Tendsto (fun t => (reach M f t^n-reach M f' t^n)/lengthAt f t^5) (𝓝[≠] τ) (𝓝 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := (ih.mul l.j.reach_limit).add (l.reach_small.mul (l.k.reach_limit.pow n))
    rw [zero_mul,zero_mul,add_zero] at hh
    apply hh.congr'
    filter_upwards with t
    rw [pow_succ,pow_succ]
    ring

lemma divided (n : ℕ) (hh : Tendsto (fun t => lengthAt f t^5/ψ t) (𝓝[≠] τ) (𝓝 c))
    (hd : Tendsto (fun t => (p t-q t)/ψ t) (𝓝[≠] τ) (𝓝 a))
    (hq : Tendsto q (𝓝[≠] τ) (𝓝 b)) :
    Tendsto (fun t => (p t/reach M f t^n-q t/reach M f' t^n)/ψ t)
      (𝓝[≠] τ) (𝓝 (a/reach M f τ^n)) := by
  have hj : 0 < reach M f τ := l.j.radius_pos
  have hk : 0 < reach M f' τ := l.k.radius_pos
  have hw := (hd.sub ((((l.power_small n).mul hh).mul hq).div (l.k.reach_limit.pow n)
    (pow_pos hk n).ne')).div (l.j.reach_limit.pow n) (pow_pos hj n).ne'
  rw [zero_mul,zero_mul,zero_div,sub_zero] at hw
  apply hw.congr'
  filter_upwards [l.j.arc.gap,l.j.reach_limit.eventually (lt_mem_nhds hj),
    l.k.reach_limit.eventually (lt_mem_nhds hk)] with t ht ha hb
  simp only [Pi.div_apply]
  field_simp
  ring

lemma headroom : Tendsto (fun t => lengthAt f t^5/(t-τ)^2) (𝓝[≠] τ) (𝓝 0) := by
  have hp := gm_pos M
  have hh := (l.j.arc.length.pow 2).div l.j.arc.first_clock (by positivity)
  rw [zero_pow (by decide : (2:ℕ)≠0),zero_div] at hh
  apply hh.congr'
  filter_upwards [l.j.arc.gap] with t ht
  rw [Pi.div_apply]
  field_simp

lemma headroom_one : Tendsto (fun t => lengthAt f t^5/(t-τ)) (𝓝[≠] τ) (𝓝 0) := by
  have hh := l.headroom.mul (nearby τ)
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := sub_ne_zero.mpr (show t≠τ from ht)
  field_simp

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space

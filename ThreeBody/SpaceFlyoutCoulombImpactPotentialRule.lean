module

public import ThreeBody.SpaceFlyoutCoulombImpactOuterMatch

/-! # Exact obstructions at the odd and even exceptional orders -/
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

lemma reach_small : Tendsto (fun t => (reach M f t-reach M f' t)/lengthAt f t^5)
    (𝓝[≠] τ) (𝓝 0) := by
  have ha := l.position.mul l.j.arc.first_clock
  have hb := (l.gap_small.mul (l.ratio.const_add 1)).const_mul (innerMass M)
  have hp := outer_pos M
  have hw : 0 < reach M f τ := l.j.radius_pos
  have hz : 0 < reach M f' τ := l.k.radius_pos
  have hh := ((ha.sub hb).div_const (outerMass M)).div (l.j.reach_limit.add l.k.reach_limit)
    (add_pos hw hz).ne'
  simp only [zero_mul,mul_zero,sub_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards [l.j.arc.gap,self_mem_nhdsWithin,
      l.j.reach_limit.eventually (lt_mem_nhds hw),l.k.reach_limit.eventually (lt_mem_nhds hz)]
    with t ht hu hv hw'
  have he := sub_ne_zero.mpr (show t≠τ from hu)
  have hc := add_pos hv hw'
  have h₁ (g : ℝ → Triple3) : inertiaAt M g t = innerMass M*lengthAt g t^2+
      outerMass M*reach M g t^2 := Echo.size_eq M g t
  rw [Pi.div_apply,h₁,h₁]
  field_simp
  ring

lemma sensor_skew : Tendsto (fun t => (sensor (inertiaAt M f) t-sensor (inertiaAt M f') t)/
    (lengthAt f t^3*(t-τ)^1)) (𝓝[≠] τ) (𝓝 0) := by
  have hh := l.acceleration.mul l.j.arc.first_small
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t hu
  have he := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp

lemma skew_zero
    (ha : Tendsto (fun t => (fieldPart M f t-fieldPart M f' t)/(lengthAt f t^3*(t-τ)))
      (𝓝[≠] τ) (𝓝 a))
    (hb : Tendsto (fun t => (tidePart M f t-tidePart M f' t)/(lengthAt f t^3*(t-τ)))
      (𝓝[≠] τ) (𝓝 (3*a)))
    (hc : Tendsto (fun t => (applied M f t-applied M f' t)/lengthAt f t^3)
      (𝓝[≠] τ) (𝓝 a)) :
    a=0 := by
  have hh := l.reaction (m:=0) l.sensor_skew (by simpa using ha : Tendsto _ _ (𝓝 a))
    (by simpa using hb : Tendsto _ _ (𝓝 (3*a))) (by simpa using hc : Tendsto _ _ (𝓝 a))
  norm_num at hh
  linarith only [hh]

lemma high_zero
    (ha : Tendsto (fun t => (fieldPart M f t-fieldPart M f' t)/(lengthAt f t^2*(t-τ)^2))
      (𝓝[≠] τ) (𝓝 (a+b)))
    (hb : Tendsto (fun t => (tidePart M f t-tidePart M f' t)/(lengthAt f t^2*(t-τ)^2))
      (𝓝[≠] τ) (𝓝 (2*a+5*b)))
    (hc : Tendsto (fun t => (applied M f t-applied M f' t)/(lengthAt f t^2*(t-τ)))
      (𝓝[≠] τ) (𝓝 (2*a))) :
    a=0 ↔ b=0 := by
  have hh := l.reaction (n:=2) (m:=1) l.acceleration ha hb
    (by simpa using hc : Tendsto _ _ (𝓝 (2*a)))
  norm_num at hh
  constructor <;> intro h <;> linarith only [hh,h]

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space

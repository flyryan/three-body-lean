module

public import ThreeBody.SpaceFlyoutCoulombImpactAxisChanges

/-! # The first variation of the cubic and the pressure-free lower orders -/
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

namespace Twin
variable (l : Twin M e D f d D' f' w τ)
include l

lemma cubic_change :
    Tendsto (fun t => (C3 M f t-C3 M f' t)/(t-τ)) (𝓝[≠] τ)
      (𝓝 (directionalSkew M f τ d-directionalSkew M f' τ w)) := by
  obtain ⟨_,hh⟩ := Multipole.third l.j.line l.j.range2
  obtain ⟨_,hk⟩ := Multipole.third l.k.line l.k.range2
  have h₁ := (hh.scale (A3 M)).slope
  have h₂ := (hk.scale (A3 M)).slope
  rw [l.cubic_value] at h₁
  have hd := h₁.sub h₂
  simp only [←sub_div,sub_sub_sub_cancel_right] at hd
  have hv := l.divided 7 l.headroom_one hd (hk.scale (A3 M)).value
  convert! hv.congr' _ using 2
  · rw [directionalSkew,directionalSkew,l.reach_aligned]
    ring
  filter_upwards with t
  simp only [C3]
  ring

lemma cubic_again (h : directionalSkew M f τ d=directionalSkew M f' τ w) :
    ∃ z, Tendsto (fun t => (C3 M f t-C3 M f' t)/(t-τ)^2) (𝓝[≠] τ) (𝓝 z) := by
  obtain ⟨_,hh⟩ := Multipole.third l.j.line l.j.range2
  obtain ⟨_,hk⟩ := Multipole.third l.k.line l.k.range2
  have h₁ := hh.scale (A3 M)
  have h₂ := hk.scale (A3 M)
  rw [directionalSkew,directionalSkew,l.reach_aligned] at h
  have hp : 0 < reach M f' τ := l.k.radius_pos
  rw [l.cubic_value,l.reach_aligned,(div_left_inj₀ (pow_pos hp 7).ne').mp h] at h₁
  have hv := l.divided 7 l.headroom (h₁.diff h₂) h₂.value
  refine ⟨_,hv.congr' ?_⟩
  filter_upwards with t
  simp only [C3]
  ring

lemma monopole_change :
    Tendsto (fun t => (C0 M f t-C0 M f' t)/lengthAt f t^5) (𝓝[≠] τ) (𝓝 0) := by
  have hp : 0 < reach M f τ := l.j.radius_pos
  have hq : 0 < reach M f' τ := l.k.radius_pos
  have hv := (l.reach_small.const_mul (-A0 M)).div (l.j.reach_limit.mul l.k.reach_limit)
    (mul_pos hp hq).ne'
  rw [mul_zero,zero_div] at hv
  apply hv.congr'
  filter_upwards [l.j.reach_limit.eventually (lt_mem_nhds hp),
    l.k.reach_limit.eventually (lt_mem_nhds hq)] with t ht hu
  rw [Pi.div_apply,C0,C0]
  field_simp
  ring

lemma mono_power :
    Tendsto (fun t => (P0 M f t-P0 M f' t)/(lengthAt f t^2*(t-τ))) (𝓝[≠] τ) (𝓝 0) := by
  have hg : Tendsto (fun t => lengthAt f t^5/(lengthAt f t^2*(t-τ)))
      (𝓝[≠] τ) (𝓝 0) := by
    have he := l.j.arc.second_small.mul l.j.length_zero
    rw [zero_mul] at he
    apply he.congr'
    filter_upwards [l.j.arc.gap] with t ht
    field_simp
  have hh := (l.divided 3 hg l.swell_small l.k.swell_limit).const_mul (-A0 M)
  rw [zero_div,mul_zero] at hh
  apply hh.congr'
  filter_upwards with t
  simp only [P0]
  ring

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space

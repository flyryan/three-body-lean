module

public import ThreeBody.SpaceFlyoutCoulombImpactCommonSeries

/-! # The cubic directional derivative is determined even at a perpendicular ray -/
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

lemma field_odd :
    Tendsto (fun t => (fieldPart M f t-fieldPart M f' t)/(lengthAt f t^3*(t-τ)))
      (𝓝[≠] τ) (𝓝 (directionalSkew M f τ d-directionalSkew M f' τ w)) := by
  obtain ⟨_,h₄⟩ := l.quartic_change
  have ha := l.quad_change.mul l.j.arc.first_small
  have hb := l.cubic_change
  have hc := h₄.mul l.j.arc.length
  have hd := l.fifth_change.mul l.j.arc.second_small
  have he := l.field_reduced.mul l.j.arc.second_small
  have hh := (((ha.add hb).add hc).add hd).add he
  simp only [mul_zero,add_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards [l.j.arc.gap,self_mem_nhdsWithin] with t ht hu
  have hn := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp
  ring

lemma tide_odd :
    Tendsto (fun t => (tidePart M f t-tidePart M f' t)/(lengthAt f t^3*(t-τ)))
      (𝓝[≠] τ) (𝓝 (3*(directionalSkew M f τ d-directionalSkew M f' τ w))) := by
  obtain ⟨_,h₄⟩ := l.quartic_change
  have ha := l.quad_change.mul l.j.arc.first_small
  have hb := l.cubic_change
  have hc := h₄.mul l.j.arc.length
  have hd := l.fifth_change.mul l.j.arc.second_small
  have he := l.tide_reduced.mul l.j.arc.second_small
  have hh := ((((ha.const_mul 2).add (hb.const_mul 3)).add (hc.const_mul 4)).add (hd.const_mul 5)).add he
  simp only [mul_zero,add_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards [l.j.arc.gap,self_mem_nhdsWithin] with t ht hu
  have hn := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp
  ring

lemma power_odd :
    Tendsto (fun t => (applied M f t-applied M f' t)/lengthAt f t^3)
      (𝓝[≠] τ) (𝓝 (directionalSkew M f τ d-directionalSkew M f' τ w)) := by
  have hh := ((l.applied_reduced.add l.power_quad).mul l.j.arc.first_small).add l.skew_rate.1
  rw [mul_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards [l.j.arc.gap,self_mem_nhdsWithin] with t ht hu
  have hn := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp
  ring

theorem odd_equal : directionalSkew M f τ d=directionalSkew M f' τ w :=
  sub_eq_zero.mp (l.skew_zero l.field_odd l.tide_odd l.power_odd)

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space

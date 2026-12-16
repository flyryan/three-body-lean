module

public import ThreeBody.SpaceFlyoutCoulombImpactOddObstruction

/-! # Exceptional equalities at order five -/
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

lemma reverse_clock :
    Tendsto (fun t => lengthAt f t^3/(t-τ)^2) (𝓝[≠] τ) (𝓝 (9*gm M/2)) := by
  have hp := gm_pos M
  simpa only [inv_div] using l.j.arc.first_clock.inv₀ (by positivity)

lemma field_even :
    Tendsto (fun t => (fieldPart M f t-fieldPart M f' t)/(lengthAt f t^2*(t-τ)^2))
      (𝓝[≠] τ) (𝓝 ((directionSpeed M f τ d-directionSpeed M f' τ w)+
        ((9*gm M/2)*(directedFifth M f τ d-directedFifth M f' τ w)))) := by
  obtain ⟨_,h₃⟩ := l.cubic_again l.odd_equal
  obtain ⟨_,h₄⟩ := l.quartic_change
  have ha := l.quad_change
  have hb := h₃.mul l.j.arc.length
  have hc := h₄.mul l.j.arc.second_small
  have hd := l.reverse_clock.mul l.fifth_change
  have he := l.field_reduced.mul l.reverse_clock
  have hh := (((ha.add hb).add hc).add hd).add he
  simp only [zero_mul,mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [l.j.arc.gap,self_mem_nhdsWithin] with t ht hu
  have hn := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp
  ring

lemma tide_even :
    Tendsto (fun t => (tidePart M f t-tidePart M f' t)/(lengthAt f t^2*(t-τ)^2))
      (𝓝[≠] τ) (𝓝 (2*(directionSpeed M f τ d-directionSpeed M f' τ w)+
        5*((9*gm M/2)*(directedFifth M f τ d-directedFifth M f' τ w)))) := by
  obtain ⟨_,h₃⟩ := l.cubic_again l.odd_equal
  obtain ⟨_,h₄⟩ := l.quartic_change
  have ha := l.quad_change
  have hb := h₃.mul l.j.arc.length
  have hc := h₄.mul l.j.arc.second_small
  have hd := l.reverse_clock.mul l.fifth_change
  have he := l.tide_reduced.mul l.reverse_clock
  have hh := ((((ha.const_mul 2).add (hb.const_mul 3)).add (hc.const_mul 4)).add (hd.const_mul 5)).add he
  simp only [zero_mul,mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [l.j.arc.gap,self_mem_nhdsWithin] with t ht hu
  have hn := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp
  ring

lemma power_even :
    Tendsto (fun t => (applied M f t-applied M f' t)/(lengthAt f t^2*(t-τ)))
      (𝓝[≠] τ) (𝓝 (2*(directionSpeed M f τ d-directionSpeed M f' τ w))) := by
  obtain ⟨_,h₃⟩ := l.skew_rate.2
  rw [l.odd_equal,sub_self] at h₃
  have hh := (l.applied_reduced.add l.power_quad).add (h₃.mul l.j.arc.length)
  rw [zero_add,mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [l.j.arc.gap,self_mem_nhdsWithin] with t ht hu
  have hn := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp
  ring

theorem paired :
    directionSpeed M f τ d=directionSpeed M f' τ w ↔
    directedFifth M f τ d=directedFifth M f' τ w := by
  have hp := gm_pos M
  have hh := l.high_zero l.field_even l.tide_even l.power_even
  rwa [mul_eq_zero,or_iff_right (by positivity : 9*gm M/2≠0),sub_eq_zero,sub_eq_zero] at hh

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space

module

public import ThreeBody.SpaceFlyoutCoulombImpactOddChange

/-! # Rates of products involving the spectator velocity -/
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

lemma Sight.aligned_rate (j : Sight M e D f τ d) :
    Tendsto (fun t => (aim M f t * along M f t -
      ⟪jacobi M f τ,d⟫ * ⟪deriv (jacobi M f) τ,d⟫)/(t-τ)) (𝓝[≠] τ)
        (𝓝 (⟪deriv (jacobi M f) τ,d⟫^2 +
          ⟪jacobi M f τ,d⟫*tug M (jacobi M f τ) d)) := by
  rw [sq]
  apply ((j.line.slope.mul j.along_limit).add
    (j.along_rate.const_mul ⟪jacobi M f τ,d⟫)).congr'
  filter_upwards with t
  ring

lemma Sight.limit_C2 (j : Sight M e D f τ d) :
    Tendsto (C2 M f) (𝓝[≠] τ)
      (𝓝 (A2 M*(L2 ⟪jacobi M f τ,d⟫ (reach M f τ^2)/reach M f τ^5))) :=
  (((Multipole.second j.line j.range2).value).div
    (j.reach_limit.pow 5) (pow_pos j.radius_pos _).ne').const_mul _

lemma Sight.limit_C3 (j : Sight M e D f τ d) :
    ∃ z, Tendsto (C3 M f) (𝓝[≠] τ) (𝓝 z) := by
  obtain ⟨_,h⟩ := Multipole.third j.line j.range2
  exact ⟨_,(h.value.div (j.reach_limit.pow 7) (pow_pos j.radius_pos _).ne').const_mul (A3 M)⟩

lemma Sight.limit_C4 (j : Sight M e D f τ d) :
    ∃ z, Tendsto (C4 M f) (𝓝[≠] τ) (𝓝 z) := by
  obtain ⟨_,_,h⟩ := Multipole.fourth j.line j.range2
  exact ⟨_,(h.value.div (j.reach_limit.pow 9) (pow_pos j.radius_pos _).ne').const_mul (A4 M)⟩


namespace Twin
variable (l : Twin M e D f d D' f' w τ)
include l

lemma swell_slope :
    Tendsto (fun t => (swell M f t-swell M f' t)/(t-τ)) (𝓝[≠] τ) (𝓝 0) := by
  have hh := l.swell_small.mul (l.j.arc.length.pow 2)
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [l.j.arc.gap] with t ht
  field_simp

lemma product_change :
    Tendsto (fun t => (aim M f t * along M f t-aim M f' t * along M f' t)/(t-τ))
      (𝓝[≠] τ) (𝓝 (⟪deriv (jacobi M f) τ,d⟫^2-⟪deriv (jacobi M f') τ,w⟫^2)) := by
  have ht : ⟪jacobi M f τ,d⟫*tug M (jacobi M f τ) d =
      ⟪jacobi M f' τ,w⟫*tug M (jacobi M f' τ) w := by
    rw [tug,tug,l.gram.nx]
    linear_combination -Detection.gravity M/‖jacobi M f' τ‖^3*l.angle_sq
  have hh := l.j.aligned_rate.sub l.k.aligned_rate
  rw [ht,add_sub_add_right_eq_sub] at hh
  apply hh.congr'
  filter_upwards with t
  rw [l.antenna]
  ring

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space

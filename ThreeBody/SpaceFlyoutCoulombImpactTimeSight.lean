module

public import ThreeBody.SpaceFlyoutCoulombImpactTimeQuad

/-! # Time expansions of the two position invariants -/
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

lemma Sight.line (j : Sight M e D f τ d) :
    Time2 τ (aim M f) ⟪jacobi M f τ,d⟫ ⟪deriv (jacobi M f) τ,d⟫
      (deflection M (jacobi M f τ) d) :=
  ⟨j.aim_second⟩

lemma Site.separated (j : Site M e D f τ) :
    ∀ᶠ t in 𝓝[≠] τ, t∈D ∧ 0 < separation (f t) := by
  filter_upwards [j.vicinity] with t ht
  obtain ⟨ha,_,hb⟩ := (ordinary_edges _).mp ht.2.2.1
  exact ⟨ht.1,lt_min (norm_pos_iff.mpr ha)
    (norm_pos_iff.mpr (by rw [←neg_sub];exact neg_ne_zero.mpr hb))⟩

lemma Site.range2 (j : Site M e D f τ) :
    Time2 τ (fun t => reach M f t^2) (reach M f τ^2) (2*swell M f τ)
      (‖deriv (jacobi M f) τ‖^2 + ⟪jacobi M f τ,Ejection.force M f τ⟫) := by
  have hp : ContinuousAt (fun t => reach M f t^2) τ :=
    (Ejection.spectator_diff j.law j.separate).continuousAt.norm.pow 2
  have hq : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => reach M f u^2) (2*swell M f t) t := by
    filter_upwards [j.separated] with t ht
    exact (Ejection.spectator_diff (j.flight.laws _ ht.1) ht.2).hasDerivAt.norm_sq
  have hd := ((Ejection.spectator_diff j.law j.separate).hasDerivAt.inner ℝ
    (Ejection.spectator_law j.flight j.here j.separate)).const_mul 2
  rw [real_inner_self_eq_norm_sq,add_comm] at hd
  have hh := quadratic_correction hp hq hd
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at hh
  exact ⟨hh⟩

lemma Site.range1 (j : Site M e D f τ) :
    Tendsto (fun t => (reach M f t-reach M f τ)/(t-τ)) (𝓝[≠] τ)
      (𝓝 (swell M f τ/reach M f τ)) := by
  have hp : 0 < reach M f τ := j.radius_pos
  have hh := j.range2.slope.div (j.reach_limit.add_const (reach M f τ)) (add_pos hp hp).ne'
  rw [←two_mul, mul_div_mul_left _ _ two_ne_zero] at hh
  apply hh.congr'
  filter_upwards [j.reach_limit.eventually (lt_mem_nhds hp)] with t ht
  rw [Pi.div_apply,sq_sub_sq,div_right_comm,mul_div_cancel_left₀ _ (add_pos ht hp).ne']

end Impact

end Tidal.LongRange

end ThreeBody.Space

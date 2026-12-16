module

public import ThreeBody.SpaceFlyoutCoulombImpactRateQuad

/-! # Odd power at an exceptional angle, with a first-order remainder -/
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

def cubicPower (M : Masses) (x y d : E) :=
  A3 M*(V3 ⟪x,d⟫ (‖x‖^2) ⟪y,d⟫ ⟪x,y⟫/‖x‖^9)

lemma Sight.odd_force (j : Sight M e D f τ d) :
    Tendsto (P3 M f) (𝓝[≠] τ)
      (𝓝 (cubicPower M (jacobi M f τ) (deriv (jacobi M f) τ) d)) ∧
    ∃ b, Tendsto (fun t => (P3 M f t -
      cubicPower M (jacobi M f τ) (deriv (jacobi M f) τ) d)/(t-τ)) (𝓝[≠] τ) (𝓝 b) := by
  let g (t : ℝ) := cubicPower M (jacobi M f t) (deriv (jacobi M f) t) (direction f τ d t)
  have hg : DifferentiableAt ℝ g τ := by
    have h₁ := Ejection.spectator_diff j.law j.separate
    have h₂ := (Ejection.spectator_law j.flight j.here j.separate).differentiableAt
    have h₃ := j.direction_rate.differentiableAt
    have hn : jacobi M f τ ≠ 0 := norm_pos_iff.mp j.radius_pos
    have hr : ‖jacobi M f τ‖^9≠0 := (pow_pos j.radius_pos _).ne'
    have hn' := h₁.norm ℝ hn
    have h₄ := (h₁.hasDerivAt.inner ℝ h₃.hasDerivAt).differentiableAt
    have h₅ := (h₂.hasDerivAt.inner ℝ h₃.hasDerivAt).differentiableAt
    have h₆ := (h₁.hasDerivAt.inner ℝ h₂.hasDerivAt).differentiableAt
    dsimp only [g,cubicPower,V3,L3]
    fun_prop (disch:=assumption)
  have ha : g =ᶠ[𝓝[≠] τ] P3 M f := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [g]
    rw [direction,ite_eq_right (show t≠τ from ht)]
    rfl
  have hz : g τ=cubicPower M (jacobi M f τ) (deriv (jacobi M f) τ) d := by
    simp only [g,direction_here]
  rw [←hz]
  refine ⟨(hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ha,
    _,hg.hasDerivAt.tendsto_slope.congr' ?_⟩
  filter_upwards [ha] with t ht
  rw [slope_def_field,ht]

lemma cubic_identity (M : Masses) (f : ℝ → Triple3) (t : ℝ) (d : E) :
    cubicPower M (jacobi M f t) (deriv (jacobi M f) t) d =
      directionalSkew M f t d-
        7*(A3 M*L3 ⟪jacobi M f t,d⟫ (reach M f t^2))*swell M f t/reach M f t^9 := by
  rw [cubicPower,V3,directionalSkew,H3,reach,swell]
  by_cases hx : ‖jacobi M f t‖=0
  · simp [hx]
  field_simp


namespace Twin
variable (l : Twin M e D f d D' f' w τ)
include l

lemma skew_rate :
    Tendsto (fun t => P3 M f t-P3 M f' t) (𝓝[≠] τ)
      (𝓝 (directionalSkew M f τ d-directionalSkew M f' τ w)) ∧
    ∃ b, Tendsto (fun t => (P3 M f t-P3 M f' t-
      (directionalSkew M f τ d-directionalSkew M f' τ w))/(t-τ)) (𝓝[≠] τ) (𝓝 b) := by
  have he : cubicPower M (jacobi M f τ) (deriv (jacobi M f) τ) d-
      cubicPower M (jacobi M f' τ) (deriv (jacobi M f') τ) w =
      directionalSkew M f τ d-directionalSkew M f' τ w := by
    rw [cubic_identity,cubic_identity,l.cubic_value,l.swell_aligned,l.reach_aligned]
    ring
  rw [←he]
  obtain ⟨ha,_,hb⟩ := l.j.odd_force
  obtain ⟨hc,_,hd⟩ := l.k.odd_force
  refine ⟨ha.sub hc,_,(hb.sub hd).congr' ?_⟩
  filter_upwards with t
  ring

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space

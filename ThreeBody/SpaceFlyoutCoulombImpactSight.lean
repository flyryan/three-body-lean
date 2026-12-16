module

public import ThreeBody.SpaceFlyoutCoulombImpactDifferential

/-! # Two-sided impact direction and the external field on each constituent -/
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
/-- A unit direction for the oriented colliding edge, common to both sides. -/
structure Sight (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (τ : ℝ) (d : E) : Prop
    extends Site M e D f τ where
  unit : ‖d‖=1
  ray : Tendsto (fun t => (lengthAt f t)⁻¹ • pair (f t)) (𝓝[≠] τ) (𝓝 d)

theorem Site.sight (j : Site M e D f τ) : ∃ d, Sight M e D f τ d := by
  obtain ⟨_,d,hd,hl⟩ := j.law.second j.same
  exact ⟨d,j,hd,hl⟩

namespace Sight
variable (j : Sight M e D f τ d)
include j


lemma variations (a : ℝ) :
    Tendsto (fun t => (lengthAt f t)⁻¹ •
      (pull (-jacobi M f t+a • pair (f t))-pull (-jacobi M f τ)))
      (𝓝[≠] τ) (𝓝 ((-a) • stretch (-jacobi M f τ) d)) := by
  have hx := (Ejection.spectator_diff j.law j.separate).hasDerivAt
  have hz := (hx.continuousAt.neg.add
    ((pair_cont.continuousAt.comp j.law.cont).const_smul a)).tendsto
  change Tendsto _ _ (𝓝 (-jacobi M f τ + a • pair (f τ))) at hz
  rw [show pair (f τ) = 0 from norm_eq_zero.mp j.zero,smul_zero,add_zero] at hz
  apply gradient (by rw [norm_neg]; exact j.radius_pos) (hz.mono_left nhdsWithin_le_nhds)
  have hg := (below_gap j.arc.scales hx).neg.add (j.ray.const_smul a)
  rw [neg_zero,zero_add] at hg
  apply hg.congr'
  filter_upwards with t
  change _ = (lengthAt f t)⁻¹ • ((-jacobi M f t + a • pair (f t)) - -jacobi M f τ)
  module

lemma pulls :
    Tendsto (fun t => (lengthAt f t)⁻¹ •
      (pull ((f t).2.1-(f t).1)-pull (-jacobi M f τ))) (𝓝[≠] τ)
      (𝓝 (Flyout.right M • stretch (-jacobi M f τ) d)) ∧
    Tendsto (fun t => (lengthAt f t)⁻¹ •
      (pull ((f t).2.2-(f t).1)-pull (-jacobi M f τ))) (𝓝[≠] τ)
      (𝓝 ((-Flyout.left M) • stretch (-jacobi M f τ) d)) := by
  have hr := j.variations (-Flyout.right M)
  rw [neg_neg] at hr
  constructor
  · apply hr.congr'
    filter_upwards with t
    rw [←neg_sub (f t).1 (f t).2.1,Flyout.first,neg_add,neg_smul]
    rfl
  apply (j.variations (Flyout.left M)).congr'
  filter_upwards with t
  rw [←neg_sub (f t).1 (f t).2.2,Flyout.second,neg_add,neg_smul,neg_neg]
  rfl

end Sight

end Impact

end Tidal.LongRange

end ThreeBody.Space

module

public import ThreeBody.SpaceFlyoutCoulombImpactPole

/-! # First-order motion of the sightline at a binary collision -/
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
namespace Sight
variable (j : Sight M e D f τ d)
include j

lemma ray_rate : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (rayAt f) (twist f t) t := by
  filter_upwards [j.vicinity,j.arc.moving,j.arc.dr] with t ht hv hh
  have hp := ht.2.2.2
  have hu := pair_deriv (ht.2.1.regular ht.2.2.1).2.1.hasDerivAt
  convert! (hh.inv hp.ne').smul hu using 1
  rw [twist,tangent,rayAt,smul_sub,smul_smul,smul_smul,
    show pairing f t/lengthAt f t^2*(lengthAt f t/pairing f t) =
      (lengthAt f t)⁻¹ by field_simp]
  module

theorem sightline :
    Tendsto (fun t => (⟪jacobi M f t,rayAt f t⟫-⟪jacobi M f τ,d⟫)/(t-τ)) (𝓝[≠] τ)
      (𝓝 ⟪deriv (jacobi M f) τ,d⟫) := by
  have hs : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
      (fun t => ⟪jacobi M f t,rayAt f t⟫-⟪jacobi M f τ,d⟫)
      (⟪deriv (jacobi M f) t,rayAt f t⟫ + ⟪jacobi M f t,twist f t⟫) t := by
    filter_upwards [j.vicinity,j.ray_rate] with t ht hu
    obtain ⟨ha,_,hc⟩ := (ordinary_edges _).mp ht.2.2.1
    have hh : 0 < separation (f t) :=
      lt_min (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (by rw [←neg_sub]; exact neg_ne_zero.mpr hc))
    rw [add_comm]
    exact ((Ejection.spectator_diff ht.2.1 hh).hasDerivAt.inner ℝ hu).sub_const _
  have hx := (Ejection.spectator_diff j.law j.separate).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={τ}ᶜ))
  have hv := (Ejection.spectator_law j.flight j.here j.separate).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={τ}ᶜ))
  have hy : Tendsto (rayAt f) (𝓝[≠] τ) (𝓝 d) := j.ray
  refine HasDerivAt.lhopital_zero_nhdsNE hs (Eventually.of_forall fun t =>
    (hasDerivAt_id' t).sub_const τ) (Eventually.of_forall fun _ => one_ne_zero) ?_ (nearby τ) ?_
  · simpa using (hx.inner (𝕜 := ℝ) hy).sub_const ⟪jacobi M f τ,d⟫
  simpa using (hv.inner (𝕜 := ℝ) hy).add (hx.inner (𝕜 := ℝ) j.stationary)

end Sight

end Impact

end Tidal.LongRange

end ThreeBody.Space

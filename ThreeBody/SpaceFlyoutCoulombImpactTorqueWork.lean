module

public import ThreeBody.SpaceFlyoutCoulombImpactTideRate

/-! # The first cubic part of the interaction, including nonplanar impacts -/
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

lemma projected_force :
    Tendsto (fun t => (⟪rayAt f t,Bounds.field M (f t)⟫/lengthAt f t -
      tide M (jacobi M f τ) d)/lengthAt f t) (𝓝[≠] τ)
      (𝓝 (3*octupole M (jacobi M f τ) d)) := by
  have h := j.tide_small.add j.skew
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [j.inner_pull,j.arc.gap] with t ht hv
  simp only [ht,inner_add_right,tidal,tide,real_inner_smul_right]
  field_simp
  ring

lemma cubic_effect :
    Tendsto (fun t => (Detection.effect M f t -
      tide M (jacobi M f τ) d*lengthAt f t^2)/lengthAt f t^3) (𝓝[≠] τ)
      (𝓝 (3*octupole M (jacobi M f τ) d)) := by
  apply j.projected_force.congr'
  filter_upwards [j.arc.gap] with t ht
  rw [rayAt,real_inner_smul_left,Detection.effect]
  field_simp

lemma power_skew :
    Tendsto (fun t => (⟪pair (deriv f t),Bounds.field M (f t)⟫/pairing f t -
      tide M (jacobi M f τ) d)/lengthAt f t) (𝓝[≠] τ)
      (𝓝 (3*octupole M (jacobi M f τ) d)) := by
  have h := (j.tangent_small.inner (𝕜:=ℝ) j.differential).add j.projected_force
  rw [inner_zero_left,zero_add] at h
  apply h.congr'
  filter_upwards [j.arc.gap,j.arc.moving] with t ht hv
  rw [tangent,real_inner_smul_left,real_inner_smul_right,inner_sub_left,real_inner_smul_left]
  field_simp
  ring

end Sight

end Impact

end Tidal.LongRange

end ThreeBody.Space

module

public import ThreeBody.SpaceFlyoutCoulombImpactFarPower

/-! # The spherical part of the external power contributes only the linear time term -/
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

theorem monopole_remainder :
    Tendsto (fun t => (farPower M f t-⟪deriv (jacobi M f) τ,Ejection.force M f τ⟫-
      workRate M (jacobi M f τ) (deriv (jacobi M f) τ)*(t-τ))/lengthAt f t^2)
      (𝓝[≠] τ) (𝓝 0) := by
  have hy := Ejection.spectator_diff j.law j.separate
  have hv := (Ejection.spectator_law j.flight j.here j.separate).differentiableAt
  have hc := (central_law M j.radius_pos hy.hasDerivAt).differentiableAt
  have hq : DifferentiableAt ℝ (farRate M f) τ :=
    (hv.inner ℝ (jerk_diff M j.radius_pos hy hv)).add (j.central_rate.differentiableAt.inner ℝ hc)
  have hp : ContinuousAt (farPower M f) τ := (hv.inner ℝ hc).continuousAt
  have hh := (quadratic_correction hp j.far_law hq.hasDerivAt).mul (j.arc.first_small.pow 2)
  have h₀ : Ejection.force M f τ = central M (jacobi M f τ) := j.force_at
  have he : farRate M f τ = workRate M (jacobi M f τ) (deriv (jacobi M f) τ) := by
    rw [farRate,h₀,real_inner_self_eq_norm_sq,workRate,add_comm]
  rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  rw [h₀]
  apply hh.congr'
  filter_upwards [j.arc.gap,self_mem_nhdsWithin] with t ht hu
  have h₁ := sub_ne_zero.mpr (show t≠τ from hu)
  simp only [farPower]
  field_simp

lemma outer_error :
    Tendsto (offsetError M f) (𝓝[≠] τ)
      (𝓝 ((M.G*M.total*(Flyout.left M*Flyout.right M)) • bend (-jacobi M f τ) d 0)) := by
  have h := ((((j.bent_limit (-Flyout.right M)).const_smul ((Flyout.right M)^2)).const_smul
    (Flyout.left M)).add (((j.bent_limit (Flyout.left M)).const_smul ((Flyout.left M)^2)).const_smul
      (Flyout.right M))).const_smul (M.G*M.total)
  convert! h using 2
  rw [show Flyout.left M = 1-Flyout.right M by linarith only [Flyout.split M]]
  module

end Sight

end Impact

end Tidal.LongRange

end ThreeBody.Space

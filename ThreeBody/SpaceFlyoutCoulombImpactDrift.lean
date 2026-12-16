module

public import ThreeBody.SpaceFlyoutCoulombImpactFlat

/-! # The odd coefficient is the derivative of the exterior binding -/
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
namespace Site
variable (j : Site M e D f τ)
include j

theorem differentiable_energy : HasDerivAt (instant M e f) 0 τ := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply j.energy_flat.congr'
  filter_upwards with t
  rw [slope_def_field]

lemma force_at :
    Ejection.force M f τ = Detection.gravity M • pull (-jacobi M f τ) := by
  have hh : -jacobi M f τ = (f τ).2.2 - (f τ).1 := by
    rw [jacobi,Flyout.offset,show pair (f τ) = 0 from norm_eq_zero.mp j.zero,
      smul_zero,sub_zero,neg_sub,j.same]
  rw [hh,Ejection.force,Flyout.offset_accel,j.same,←add_smul,Flyout.split,one_smul]
  rfl

lemma field_power :
    outerMass M * ⟪deriv (jacobi M f) τ,Ejection.force M f τ⟫ =
      -(Impact.exterior M (f τ))*dilationAt M f τ / inertiaAt M f τ := by
  have hp := j.radius_pos
  have ho := outer_pos M
  rw [j.force_at,real_inner_smul_right,pull,norm_neg,real_inner_smul_right,inner_neg_right,
    real_inner_comm,j.exterior_at,j.inertia,j.expansion]
  field_simp

theorem exterior_derivative :
    HasDerivAt (exteriorDatum M e f)
      (-(Impact.exterior M (f τ))*dilationAt M f τ / inertiaAt M f τ) τ := by
  rw [←j.field_power]
  have hd := Ejection.spectator_law j.flight j.here j.separate
  have hc := ((j.differentiable_energy.const_mul (innerMass M)).add
    ((hd.norm_sq.const_mul (outerMass M)).div_const 2)).const_add e
  rw [mul_zero,zero_add] at hc
  convert! hc using 1
  · ext t
    rw [Pi.add_apply,inner_energy,exteriorDatum]
    ring
  ring

theorem drift :
    Tendsto (fun t => (exteriorDatum M e f t-exteriorDatum M e f τ)/(t-τ)) (𝓝[≠] τ)
      (𝓝 (-(Impact.exterior M (f τ))*dilationAt M f τ / inertiaAt M f τ)) := by
  apply j.exterior_derivative.tendsto_slope.congr'
  filter_upwards with t
  rw [slope_def_field]

end Site

end Impact

end Tidal.LongRange

end ThreeBody.Space

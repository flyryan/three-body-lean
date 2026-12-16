module

public import ThreeBody.SpaceFlyoutCoulombImpactFarLinear

/-! # The external power receives exactly half the angular variation per unit time -/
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

lemma bend_rate (M : Masses) (hx : 0 < ‖x‖) (y d : E) :
    (M.G*M.m₁)*⟪y,bend (-x) d 0⟫=tideRate M x y d/2 := by
  have ht : tilt ‖x‖ ‖x‖ (-⟪x,d⟫) 0 = -⟪x,d⟫/‖x‖ := by
    rw [tilt,add_zero,←two_mul]
    field_simp
  rw [bend,zero_smul,add_zero,norm_neg,inner_neg_left,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,inner_neg_right,real_inner_comm x y,curlQ,curlF,ht,tideRate]
  have hp := M.grav
  have hq := M.h₁
  field_simp
  ring

lemma mass_bend (M : Masses) :
    outerMass M * (M.G*M.total*(Flyout.left M*Flyout.right M)) =
      innerMass M * (M.G*M.m₁) := by
  have ht := M.total_pos
  have hz := add_pos M.h₂ M.h₃
  rw [outerMass,innerMass,Flyout.left,Flyout.right]
  field_simp

theorem Sight.external_power (j : Sight M e D f τ d) :
    Tendsto (fun t => (⟪deriv (jacobi M f) t,Ejection.force M f t⟫-
      ⟪deriv (jacobi M f) τ,Ejection.force M f τ⟫-
      workRate M (jacobi M f τ) (deriv (jacobi M f) τ)*(t-τ))/lengthAt f t^2)
      (𝓝[≠] τ) (𝓝 ((innerMass M*(tideRate M (jacobi M f τ)
        (deriv (jacobi M f) τ) d/2))/outerMass M)) := by
  have hv := (Ejection.spectator_law j.flight j.here j.separate).continuousAt.tendsto
  have hh := j.monopole_remainder.add
    ((hv.mono_left nhdsWithin_le_nhds).inner (𝕜:=ℝ) j.outer_error)
  rw [zero_add,real_inner_smul_right,show
    M.G*M.total*(Flyout.left M*Flyout.right M)*⟪deriv (jacobi M f) τ,bend (-jacobi M f τ) d 0⟫ =
    innerMass M*(tideRate M (jacobi M f τ) (deriv (jacobi M f) τ) d/2)/outerMass M by
      rw [←bend_rate M j.radius_pos,eq_div_iff (outer_pos M).ne',mul_comm _ (outerMass M),
        ←mul_assoc,mass_bend,mul_assoc]] at hh
  apply hh.congr'
  filter_upwards [j.outer_pull,j.arc.gap] with t ht hp
  rw [ht,inner_add_right,farPower,central,real_inner_smul_right,real_inner_smul_right]
  field_simp
  ring

end Impact

end Tidal.LongRange

end ThreeBody.Space

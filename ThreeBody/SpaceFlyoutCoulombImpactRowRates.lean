module

public import ThreeBody.SpaceFlyoutCoulombImpactRowResponse
public import ThreeBody.SpaceFlyoutCoulombImpactDuoSixteen

/-! # Matching the rates to the physical multipoles -/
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
open ContactSeries

/-- The fourth multipole rate multiplied by the fourth power
of the pair binding coefficient. The direction d is held fixed. -/
def quarticRate (M : Masses) (x y d : E) :=
  binding M^4*A4 M/‖x‖^5*shift₄ (⟪x,d⟫/‖x‖) (⟪x,y⟫/‖x‖^2) (⟪y,d⟫/‖x‖)

namespace ContactSeries
lemma second_scale (M : Masses) (y d : E) (hx : 0<‖x‖) :
    M.G*M.m₁/‖x‖^3*shift₂ (⟪x,d⟫/‖x‖) (⟪x,y⟫/‖x‖^2) (⟪y,d⟫/‖x‖)=
    tideRate M x y d/2 := by
  unfold shift₂ L2 tideRate
  field_simp
  ring

lemma third_scale (M : Masses) (f : ℝ → Triple3) (τ α : ℝ) (d : E)
    (hx : 0<‖jacobi M f τ‖) :
    innerMass M*(α*binding M)^2 * (M.G*M.m₁/reach M f τ^3) *
      ((left M-right M)*(α*binding M/reach M f τ)) *
      shift₃ (⟪jacobi M f τ,d⟫/reach M f τ) (swell M f τ/reach M f τ^2)
        (⟪deriv (jacobi M f) τ,d⟫/reach M f τ) =
      α^3*(skewChange M f τ d-7*(coreWeight M*(binding M*octupole M (jacobi M f τ) d))*
        (swell M f τ/reach M f τ^2)) := by
  rw [←static_cubic _ _ _ _ hx,←moving_cubic]
  unfold pedestal H3 shift₃ L3 A3 A2 reach
  field_simp

lemma split_four (M : Masses) (k : ℝ) :
    ((left M-right M)*k)^2+left M*right M*k^2=(left M^3+right M^3)*k^2 := by
  linear_combination -(k^2*(left M^2-left M*right M+right M^2))*Flyout.split M

lemma fourth_scale (M : Masses) (x y d : E) (α : ℝ) :
    innerMass M*(α*binding M)^2 * (M.G*M.m₁/‖x‖^3) *
      (((left M-right M)*(α*binding M/‖x‖))^2+
        left M*right M*(α*binding M/‖x‖)^2) *
      shift₄ (⟪x,d⟫/‖x‖) (⟪x,y⟫/‖x‖^2) (⟪y,d⟫/‖x‖)=α^4*quarticRate M x y d := by
  rw [split_four,quarticRate,A4,A2]
  simp only [div_eq_mul_inv,←inv_pow]
  ring

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space

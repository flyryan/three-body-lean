module

public import ThreeBody.SpaceFlyoutCoulombImpactQuadraticEnergy

/-! # The term of order two in physical time in the external part of the signal -/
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
def curvature (M : Masses) (x y : E) := outerMass M*workRate M x y

lemma curvature_eq (hx : 0 < ‖x‖) (M : Masses) (y : E) :
    curvature M x y = outerMass M * (Detection.gravity M^2/‖x‖^4+
      Detection.gravity M*(3*⟪x,y⟫^2/‖x‖^5-‖y‖^2/‖x‖^3)) := by
  rw [curvature,workRate,central,norm_smul,pull,norm_smul,norm_neg,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,sq_abs,jerk,real_inner_smul_right,stretch,
    inner_sub_right,real_inner_smul_right,inner_neg_left,inner_neg_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,norm_neg,real_inner_comm x y]
  field_simp

lemma OuterGram.curvature_match (h : OuterGram x y A B) (hx : 0 < ‖x‖) (M : Masses) :
    curvature M x y=curvature M A B := by
  rw [curvature_eq hx,curvature_eq (h.nx ▸ hx : 0 < ‖A‖),h.nx,h.xy,h.ny]

theorem Sight.exterior_cubic (j : Sight M e D f τ d) :
    Tendsto (fun t => (exteriorDatum M e f t-exteriorDatum M e f τ -
       rateOf (inertiaAt M f) τ (Impact.exterior M (f τ))*(t-τ)-
       binding M*tide M (jacobi M f τ) d/(2*gm M)*lengthAt f t^2)/lengthAt f t^3)
      (𝓝[≠] τ) (𝓝 (binding M/gm M*octupole M (jacobi M f τ) d+
        curvature M (jacobi M f τ) (deriv (jacobi M f) τ)/(9*gm M))) := by
  have hv := (j.cubic_work.const_mul (innerMass M)).add (j.outer_cubic.const_mul (outerMass M))
  rw [curvature,Channel.mass_identity,mul_div_assoc (outerMass M)]
  apply hv.congr'
  filter_upwards with t
  rw [rateOf,←dilationAt,←j.field_power,exteriorDatum,exteriorDatum]
  have hz := Site.inner_energy M e f t
  have hc := Site.inner_energy M e f τ
  rw [show Impact.exterior M (f t) =
    innerMass M * instant M e f t - e + outerMass M * ‖deriv (jacobi M f) t‖^2/2 by
      linarith only [hz],
    show Impact.exterior M (f τ) =
    innerMass M * instant M e f τ - e + outerMass M * ‖deriv (jacobi M f) τ‖^2/2 by
      linarith only [hc],←Channel.mass_identity M]
  ring

end Impact

end Tidal.LongRange

end ThreeBody.Space

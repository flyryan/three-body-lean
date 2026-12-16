module

public import ThreeBody.SpaceFlyoutCoulombImpactTorqueNear

/-! # The quadratic deflection of the collision direction -/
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

def glint (M : Masses) (x d : E) :=
  3/7*(3*M.G*M.m₁*⟪x,d⟫/‖x‖^5)*(‖x‖^2-⟪x,d⟫^2)

lemma kick_inner (M : Masses) (x : E) (hd : ‖d‖=1) :
    ⟪(3/7:ℝ) • angularKick M x d,moment d x⟫ = glint M x d := by
  rw [real_inner_smul_left,angularKick,Shooting.Inclined.dot_moment,
    real_inner_self_eq_norm_sq,hd,stretch,norm_neg,glint]
  simp only [real_inner_smul_left,inner_sub_left,inner_neg_left,
    real_inner_self_eq_norm_sq,hd,real_inner_comm d x]
  ring

lemma twist_inner (ht : 0 < lengthAt f t) (hv : pairing f t≠0) (x : E) (a : ℝ) :
    ⟪(lengthAt f t^2*a)⁻¹ • BoundedPair.turn f t,moment (rayAt f t) x⟫ =
      ⟪x,twist f t⟫/a := by
  rw [real_inner_smul_left,BoundedPair.turn,spin,Shooting.Inclined.dot_moment,
    twist,tangent,rayAt]
  simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (pair (f t)) x,real_inner_comm (pair (deriv f t)) x,
    show ‖pair (f t)‖=lengthAt f t from rfl,
    show ⟪pair (deriv f t),pair (f t)⟫=pairing f t from real_inner_comm _ _]
  simp only [mul_inv,div_eq_mul_inv]
  field_simp

theorem Sight.bending (j : Sight M e D f τ d) :
    Tendsto (fun t => ⟪jacobi M f t,twist f t⟫/(t-τ)) (𝓝[≠] τ)
      (𝓝 (glint M (jacobi M f τ) d)) := by
  have hy := (Ejection.spectator_diff j.law j.separate).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={τ}ᶜ))
  have hh := j.impulse.inner (𝕜:=ℝ) (moment_limit j.ray hy)
  rw [kick_inner M _ j.unit] at hh
  apply hh.congr'
  filter_upwards [j.arc.gap,j.arc.moving] with t ht hu
  exact twist_inner ht hu _ _

end Impact

end Tidal.LongRange

end ThreeBody.Space

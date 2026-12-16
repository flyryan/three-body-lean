module

public import ThreeBody.SpaceFlyoutCoulombImpactCubicWork

/-! # The acceleration of the spectator is differentiable across every binary -/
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
def central (M : Masses) (x : E) := Detection.gravity M • pull (-x)
def jerk (M : Masses) (x y : E) := Detection.gravity M • stretch (-x) y

def workRate (M : Masses) (x y : E) :=
  ‖central M x‖^2 + ⟪y,jerk M x y⟫

lemma Sight.central_rate (j : Sight M e D f τ d) :
    HasDerivAt (Ejection.force M f)
      (jerk M (jacobi M f τ) (deriv (jacobi M f) τ)) τ := by
  have hx := (Ejection.spectator_diff j.law j.separate).hasDerivAt
  have hg := gradient (x:=-jacobi M f τ) (ρ:=fun t => t-τ)
    (Z:= fun t => -jacobi M f t) (d:=deriv (jacobi M f) τ) (a:= -1)
    (by rw [norm_neg];exact j.radius_pos)
    (hx.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by rw [neg_one_smul];exact hx.neg.tendsto_slope)
  obtain ⟨w,hw⟩ := j.bound
  have hh := (hg.const_smul (Detection.gravity M)).add (j.arc.second_small.smul hw)
  rw [neg_neg,one_smul,zero_smul,add_zero] at hh
  rw [hasDerivAt_iff_tendsto_slope]
  apply hh.congr'
  filter_upwards [j.outer_pull] with t ht
  change _ = (t-τ)⁻¹ • (Ejection.force M f t-Ejection.force M f τ)
  rw [ht,j.force_at]
  module

lemma Sight.outer_power (j : Sight M e D f τ d) :
    HasDerivAt (fun t => ⟪deriv (jacobi M f) t,Ejection.force M f t⟫)
      (workRate M (jacobi M f τ) (deriv (jacobi M f) τ)) τ := by
  have h := (Ejection.spectator_law j.flight j.here j.separate).inner ℝ j.central_rate
  rw [real_inner_self_eq_norm_sq,add_comm,j.force_at] at h
  exact h

end Impact

end Tidal.LongRange

end ThreeBody.Space

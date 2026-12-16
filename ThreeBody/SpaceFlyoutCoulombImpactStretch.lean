module

public import ThreeBody.SpaceFlyoutCoulombImpactSight

/-! # Separation of the pair tide and the spectator acceleration -/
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
/-- The scalar stretching rate in the limiting line of the impact. -/
def tide (M : Masses) (y d : E) := ⟪d,(M.G*M.m₁) • stretch (-y) d⟫

lemma tide_eq (hy : 0 < ‖y‖) (hd : ‖d‖=1) :
    tide M y d = M.G*M.m₁/‖y‖^3*(3*⟪y,d⟫^2/‖y‖^2-1) := by
  rw [tide,real_inner_smul_right,stretch_inner (by rwa [norm_neg]) hd,norm_neg,
    inner_neg_left,neg_sq]
  ring

namespace Sight
variable (j : Sight M e D f τ d)
include j


lemma differential :
    Tendsto (fun t => (lengthAt f t)⁻¹ • Bounds.field M (f t)) (𝓝[≠] τ)
      (𝓝 ((M.G*M.m₁) • stretch (-jacobi M f τ) d)) := by
  have hg := (j.pulls.1.sub j.pulls.2).const_smul (M.G*M.m₁)
  rw [neg_smul,sub_neg_eq_add,add_comm (Flyout.right M • _),←add_smul,
    Flyout.split,one_smul] at hg
  apply hg.congr'
  filter_upwards with t
  rw [Bounds.field]
  module

lemma effect :
    Tendsto (fun t => Detection.effect M f t/lengthAt f t^2) (𝓝[≠] τ)
      (𝓝 (tide M (jacobi M f τ) d)) := by
  apply (j.ray.inner (𝕜 := ℝ) j.differential).congr'
  filter_upwards with t
  rw [real_inner_smul_left,real_inner_smul_right,Detection.effect]
  ring

lemma acceleration :
    Tendsto (fun t => (lengthAt f t)⁻¹ • (Ejection.force M f t-Ejection.force M f τ))
      (𝓝[≠] τ) (𝓝 0) := by
  have hg := ((j.pulls.1.const_smul (Flyout.left M)).add
    (j.pulls.2.const_smul (Flyout.right M))).const_smul (M.G*M.total)
  rw [show (M.G*M.total) • (Flyout.left M • Flyout.right M • stretch (-jacobi M f τ) d +
    Flyout.right M • (-Flyout.left M) • stretch (-jacobi M f τ) d) = 0 by module] at hg
  apply hg.congr'
  filter_upwards with t
  rw [j.force_at,Ejection.force,Flyout.offset_accel,Detection.gravity,
    show Flyout.left M = 1-Flyout.right M by linarith only [Flyout.split M]]
  module

end Sight

end Impact

end Tidal.LongRange

end ThreeBody.Space

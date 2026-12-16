module

public import ThreeBody.SpaceFlyoutCoulombImpactPerpendicularTie

/-! # An exact local test for ambiguity of the fifteen-order reading -/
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
namespace Fork
open Multipole
variable {x' y' d' : E} {P' : Triple3} {z₁ : Imprint}

lemma opposite (M : Masses) (e : ℝ) (hx : 0<‖x‖)
    (hd : ‖d‖=1) (hz : Nodal x d) (y : E) :
    seven M e x y d=seven M e x y (-d) ∧ eighth M e x y d=eighth M e x y (-d) ∧
    ninth M x y d=ninth M x y (-d) := by
  have ht : tide M x d=tide M x (-d) := by
    rw [tide_eq hx hd,tide_eq hx (by rwa [norm_neg] : ‖-d‖=1),inner_neg_right,neg_sq]
  have hp : oddPart x d=oddPart x (-d) := by
    rw [odd_factor hx,odd_factor hx,inner_neg_right,neg_sq,show 5*⟪x,d⟫^2=3*‖x‖^2 from hz,
      sub_self,zero_div,zero_mul,zero_mul]
  simp only [seven,eighth,ninth,ht,octupole,hp,tideRate,inner_neg_right,neg_sq,
    true_and]
  ring

theorem nodal_split (M : Masses) (e : ℝ)
    (hx : 0<‖x‖) (hd : ‖d‖=1)
    (hm : M.m₂≠M.m₃) (hz : Nodal x d) (hs : oddSlope x y d=0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Split 15 M e e t x y d x y (-d) := by
  obtain ⟨h₁,h₂,h₃⟩ := opposite M e hx hd hz y
  apply split_odd M e hx hd (by rw [norm_neg,hd]) h₁ h₂ h₃
  · right
    rw [oddSlope_neg,hs,neg_zero]
  right
  refine ⟨hm,?_⟩
  rw [inner_neg_right]
  unfold Nodal at hz
  intro he
  have hn : ⟪x,d⟫=0 := by linarith only [he]
  rw [hn] at hz
  nlinarith only [hz,hx]


end Fork

end Impact

end Tidal.LongRange

end ThreeBody.Space

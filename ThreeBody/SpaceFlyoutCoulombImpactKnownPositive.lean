module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownWideP

/-! # Bernstein identity from the sixteenth row -/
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
namespace ContactSeries
namespace Resolution

namespace Wide

variable {a b T D : ℝ}

def factor (T D : ℝ) := 175+125*D*T-21*D*T^2

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 5000 in
theorem certificate_eq (j : Candidate 1 a b T D) (ht : T<2) :
    certificate a T D =
      -144000*(factor T D)^2*T^3*D*Frame.speed a b (1/T) (1/(T^2*D)) := by
  have ht₀ := j.time
  have hd := j.mix
  have hf : 0<factor T D := by
    unfold factor
    linarith only [mul_pos (mul_pos hd ht₀) (show 0<125-21*T by linarith only [ht])]
  have hb : b = (225+75*D*T-a*(525+125*D*T))/(3*factor T D) := by
    apply (eq_div_iff (by positivity)).2
    unfold factor
    linarith only [j.balance]
  rw [hb]
  unfold Frame.speed certificate slice0 slice1 slice2
  field_simp
  unfold factor
  ring

end Wide

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space

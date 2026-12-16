module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownBound
public import ThreeBody.SpaceFlyoutCoulombImpactKnownC15
public import ThreeBody.SpaceFlyoutCoulombImpactKnownC17
public import ThreeBody.SpaceFlyoutCoulombImpactKnownRuleProof

/-! # Residual velocity rows on the narrow chart -/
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

namespace Narrow

/-- Remainder of the skew after removing a single small factor. -/
structure Location (d₀ : Frame) (N T D : ℝ) : Prop where
  skew : d₀.m = -T
  mix : d₀.K=T*D
  square : d₀.sqV=T*N
  pos : 0<T
  sum : d₀.eq12=0

namespace Location

variable {d₀ : Frame} {N T D : ℝ} (j₀ : Location d₀ N T D)
include j₀

lemma speed (j : Frame.Base d₀.sqU d₀.sqV d₀.m d₀.K) : 0≤P3 d₀.sqU N T D := by
  apply nonneg_of_mul_nonneg_right _ j₀.pos
  have h := j.motion
  rw [j₀.skew,j₀.mix,j₀.square] at h
  unfold Frame.speed at h
  unfold P3
  convert h using 1
  ring

lemma row15 (h : d₀.eq15=0) :
    P4 d₀.sqU N T*d₀.p+P5 d₀.sqU N T*d₀.q=0 := by
  have hx : P4 d₀.sqU N T*d₀.p+P5 d₀.sqU N T*d₀.q=11*d₀.eq15 := by
    unfold P4 P5 Frame.eq15
    rw [Frame.total_eq j₀.sum,j₀.skew,j₀.square]
    ring
  rw [hx,h,mul_zero]

lemma row17 (h : d₀.eq17=0) :
    P6 d₀.sqU N T D*d₀.p+P7 d₀.sqU N T D*d₀.q=0 := by
  apply mul_left_cancel₀ j₀.pos.ne'
  rw [mul_zero,←h]
  unfold P6 P7 Frame.eq17
  rw [j₀.skew,j₀.mix,j₀.square]
  ring

end Location
end Narrow

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space

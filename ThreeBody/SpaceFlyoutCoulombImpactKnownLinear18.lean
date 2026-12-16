module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownBridge
public import ThreeBody.SpaceFlyoutCoulombImpactKnownC18

/-! # The reduced quadratic row at degree 18 -/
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

namespace Narrow.Location

variable {d₀ : Frame} {N T D : ℝ}

/- Cancel the average velocity with the sixteenth row before
substitution. No coefficient of the two remaining velocities has to
be nonzero. -/
set_option maxHeartbeats 13500000 in
set_option maxRecDepth 6000 in
lemma row18 (j₀ : Location d₀ N T D) (hk : d₀.eq16=0) (h : d₀.eq18=0) :
    P8 d₀.sqU N T D+d₀.tau*form (P9 d₀.sqU N T) (P10 d₀.sqU N T)
      (P11 d₀.sqU N T) d₀.p d₀.q=0 := by
  let R := 170*d₀.G+5775*d₀.sqU*d₀.m+865*d₀.sqU+1925*d₀.sqV*d₀.m+
    865*d₀.sqV-825*d₀.m-173
  have he : 4015*d₀.eq18-7722*R*d₀.eq16=0 := by rw [hk,h]; ring
  apply mul_left_cancel₀ j₀.pos.ne'
  rw [mul_zero,←he]
  unfold form P8 P9 P10 P11 Frame.eq18 Frame.eq16 R
  rw [Frame.total_eq j₀.sum,j₀.skew,j₀.mix,j₀.square]
  ring

end Narrow.Location

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space

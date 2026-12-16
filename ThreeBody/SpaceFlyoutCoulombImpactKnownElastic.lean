module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownEarly

/-! # Eighteenth row after eliminating the unknown mean energy. -/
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
variable {d₀ : Frame} {N T D : ℝ} (j₀ : Location d₀ N T D)
include j₀

lemma fifteen (h : P4 d₀.sqU N T*d₀.p+P5 d₀.sqU N T*d₀.q=0) : d₀.eq15=0 := by
  have hx : P4 d₀.sqU N T*d₀.p+P5 d₀.sqU N T*d₀.q=11*d₀.eq15 := by
    unfold P4 P5 Frame.eq15
    rw [Frame.total_eq j₀.sum,j₀.skew,j₀.square]
    ring
  linarith only [hx,h]

lemma axial : d₀.axial=T*P6 d₀.sqU N T D := by
  unfold P6 Frame.axial
  rw [j₀.skew,j₀.mix,j₀.square]
  ring

lemma lateral : d₀.lateral=T*P7 d₀.sqU N T D := by
  unfold P7 Frame.lateral
  rw [j₀.skew,j₀.mix,j₀.square]
  ring

set_option maxHeartbeats 13500000 in
set_option maxRecDepth 6000 in
theorem eliminate18 (hk : d₀.eq16=0) :
    d₀.eq18=0 ↔ P8 d₀.sqU N T D+d₀.tau*form (P9 d₀.sqU N T) (P10 d₀.sqU N T)
      (P11 d₀.sqU N T) d₀.p d₀.q=0 := by
  refine ⟨j₀.row18 hk,fun h => ?_⟩
  let R := 170*d₀.G+5775*d₀.sqU*d₀.m+865*d₀.sqU+1925*d₀.sqV*d₀.m+
    865*d₀.sqV-825*d₀.m-173
  suffices he : 4015*d₀.eq18-7722*R*d₀.eq16=0 by
    rw [hk,mul_zero] at he
    linarith only [he]
  rw [←mul_zero T,←h]
  unfold form P8 P9 P10 P11 Frame.eq18 Frame.eq16 R
  rw [Frame.total_eq j₀.sum,j₀.skew,j₀.mix,j₀.square]
  ring

end Narrow.Location

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space

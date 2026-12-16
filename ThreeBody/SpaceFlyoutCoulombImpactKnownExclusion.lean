module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownBoxes
public import ThreeBody.SpaceFlyoutCoulombImpactKnownLocation

/-! # The reflected-energy branch cannot agree through degree twenty -/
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

theorem empty {a b T D : ℝ} (j : Candidate a b T D)
    (ha : a ∈ Icc (0:ℝ) (1/32)) (ht : T ∈ Icc (0:ℝ) (1/16))
    (hd : D ∈ Icc (0:ℝ) (3/8)) : False := by
  exact box1 (survives j)
    (Band.domain ha.1 (ha.2.trans (by norm_num [Band.unit])))
    (Band.domain ht.1 (ht.2.trans (by norm_num [Band.unit])))
    (Band.domain hd.1 (hd.2.trans (by norm_num [Band.unit])))

end Narrow

namespace Frame

/-- A reflected-energy pair fails at least one of these seven rows.
In particular, there is no need to measure the nineteenth coefficient. -/
theorem impossible {d₀ : Frame} (j : d₀.Valid)
    (h12 : (d₀.atSign 1).c12=(d₀.atSign (-1)).c12)
    (h14 : (d₀.atSign 1).c14=(d₀.atSign (-1)).c14)
    (h15 : (d₀.atSign 1).c15=(d₀.atSign (-1)).c15)
    (h16 : (d₀.atSign 1).c16=(d₀.atSign (-1)).c16)
    (h17 : (d₀.atSign 1).c17=(d₀.atSign (-1)).c17)
    (h18 : (d₀.atSign 1).c18=(d₀.atSign (-1)).c18)
    (h20 : (d₀.atSign 1).c20=(d₀.atSign (-1)).c20) : False := by
  obtain ⟨_,_,_,_,hc,ha,ht,hd⟩ := j.survivors
    (vanishes12 j h12) (vanishes14 j h14) (vanishes15 j h15) (vanishes16 j h16)
    (vanishes17 j h17) (vanishes18 j h18) (vanishes20 j h20)
  exact Narrow.empty hc ha ht hd

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space

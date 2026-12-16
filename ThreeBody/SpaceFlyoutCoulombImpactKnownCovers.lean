module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownReject

/-! # Two closed mass bands, checked by kernel evaluation. -/
@[expose] public section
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

namespace Locator

def splitBand : Band := ⟨2364389804369510,2392537302040576⟩
def slowBand : Band := ⟨42221246506598,45035996273705⟩
def fastBand : Band := ⟨37999121855938,38280596832650⟩

set_option maxHeartbeats 18000000
set_option maxRecDepth 8000

theorem box18 : Band.Clear (reject 18) splitBand slowBand domain := by
  refine Band.checked
    (.z (.z (.z (.z .leaf (.z .leaf (.z .leaf .leaf))) (.z (.z (.z (.z .leaf (.z (.z .leaf .leaf) (.z
      .leaf .leaf))) (.z (.z (.z .leaf .leaf) (.z .leaf .leaf)) (.z (.z .leaf .leaf) .leaf))) (.z (.z
      .leaf .leaf) .leaf)) (.z (.z .leaf (.z .leaf .leaf)) (.z (.z .leaf .leaf) .leaf)))) (.z (.z (.z
      (.z .leaf .leaf) .leaf) (.z .leaf .leaf)) (.z .leaf .leaf))) (.z (.z (.z .leaf .leaf) (.z .leaf
      (.z .leaf .leaf))) (.z (.z (.z .leaf .leaf) (.z (.z .leaf .leaf) (.z .leaf (.z .leaf .leaf))))
      (.z (.z (.z (.z .leaf .leaf) (.z .leaf (.z .leaf .leaf))) (.z (.z (.z .leaf .leaf) (.z .leaf
      .leaf)) (.z .leaf .leaf))) (.z (.z .leaf .leaf) .leaf))))) ?_
  decide +kernel

theorem box19 : Band.Clear (reject 19) splitBand fastBand domain := by
  refine Band.checked
    (.z (.z (.z (.z .leaf (.z .leaf (.z .leaf (.z .leaf (.z .leaf .leaf))))) (.z (.z (.z (.z (.z (.z
      .leaf .leaf) (.z .leaf .leaf)) (.z (.z .leaf .leaf) .leaf)) (.z .leaf .leaf)) (.z .leaf .leaf))
      (.z (.z .leaf .leaf) (.z .leaf (.z .leaf .leaf))))) (.z (.z (.z (.z .leaf .leaf) (.z .leaf
      .leaf)) (.z .leaf .leaf)) (.z .leaf .leaf))) (.z (.z (.z .leaf .leaf) (.z .leaf (.z .leaf
      .leaf))) (.z (.z (.z .leaf .leaf) (.z (.z .leaf .leaf) (.z (.z .leaf .leaf) (.z .leaf .leaf))))
      (.z (.z (.z (.z .leaf .leaf) (.z (.z .leaf .leaf) (.z .leaf .leaf))) (.z (.z (.z .leaf .leaf)
      .leaf) .leaf)) (.z (.z .leaf .leaf) .leaf))))) ?_
  decide +kernel

end Locator

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space

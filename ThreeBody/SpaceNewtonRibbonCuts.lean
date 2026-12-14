module

public import ThreeBody.SpaceNewtonRibbonEpisodes

/-! # Uniform separating times for the seven-encounter calculation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}

/-- Dyadic choices for this dataset only. There is no need for exact
model inputs at these times nor for cuts to coincide with panel ends. -/
def sevenCuts : ℕ → ℚ
  | 0 => 0
  | 1 => 5/2
  | 2 => 7/2
  | 3 => 43/8
  | 4 => 8
  | 5 => 75/8
  | 6 => 87/8
  | _ => 12

variable {ws : List Piece}

/-- Convenient specialization. In addition to the old count use
`divides C.size b₁.clock ts 12 (ws.map (band C.size)) sevenCuts`. -/
theorem seven_components (hl : C.model.Matches M₀) (hn : Tight.Nearby C.model C.perturb M)
    (H : MaximalFlight M Q V D F) (hx : |x| ≤ 1)
    (hq : ‖Q-b₁.point C.size x‖ ≤ (b₁.eq:ℝ)) (hv : ‖V-b₁.rate x‖ ≤ (b₁.ev:ℝ))
    (hs : accepts C b₁ ts 12 ws = true) (hn₇ : ts.length = 7)
    (hw : divides C.size b₁.clock ts 12 (ws.map (band C.size)) sevenCuts = true) :
    Set.ncard ((connectedComponentIn (CloseTimes F 0 12)) '' CloseTimes F 0 12) = 7 := by
  simpa [hn₇] using (episodes hl hn H hx hq hv hs hw).2.2.1

end Ribbon

end Newton

end ThreeBody.Space

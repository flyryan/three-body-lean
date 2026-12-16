module

public import ThreeBody.SpaceFlyoutCoulombImpactRowShape20

/-! # One binary observation map through degree twenty -/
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
/-- A finite polynomial on eleven real inputs. Its value outside the
advertised range is a dummy zero. -/
def Data.coefficient (b : Data) : ℕ → ℝ
  | 0 => b.c0
  | 1 => b.c1
  | 2 => b.c2
  | 3 => b.c3
  | 4 => b.c4
  | 5 => b.c5
  | 6 => b.c6
  | 7 => b.c7
  | 8 => b.c8
  | 9 => b.c9
  | 10 => b.c10
  | 11 => b.c11
  | 12 => b.c12
  | 13 => b.c13
  | 14 => b.c14
  | 15 => b.c15
  | 16 => b.c16
  | 17 => b.c17
  | 18 => b.c18
  | 19 => b.c19
  | 20 => b.c20
  | _ => 0

namespace Reduced
variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
include l

theorem finite {I Λ : ℝ} (hb : Balanced m I Λ) (hn : n≤20) :
    signal I Λ v₀ n=(data I Λ m o).coefficient n := by
  have u := l.readings hb
  interval_cases n
  · exact u.row0
  · exact u.row1
  · exact u.row2
  · exact u.row3
  · exact u.row4
  · exact u.row5
  · exact u.row6
  · exact u.row7
  · exact u.row8
  · exact u.row9
  · exact u.row10
  · exact u.row11
  · exact u.row12
  · exact u.row13
  · exact u.row14
  · exact l.row15 hb
  · exact l.row16 hb
  · exact l.row17 hb
  · exact l.row18 hb
  · exact l.row19 hb
  · exact l.row20 hb

end Reduced

namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l

theorem coefficient (hn : n≤20) :
    term (chart (inertiaAt M f) τ) n=
    (snapshot M ℓ (instant M e f τ) (jacobi M f τ) (deriv (jacobi M f) τ) d).coefficient n := by
  rw [snapshot_eq _ _ _ _ _ l.positive l.radius_pos,←l.radius,l.expansion]
  exact l.reduced.finite l.balance hn

end Frame

theorem observed (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q) (hn : n≤20) :
    term (chart (inertiaAt M f) τ) n=
    (snapshot M ℓ (instant M e f τ) (jacobi M f τ) (deriv (jacobi M f) τ) d).coefficient n := by
  obtain ⟨_,_,l⟩ := normalized j hl H ho
  exact l.coefficient hn

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space

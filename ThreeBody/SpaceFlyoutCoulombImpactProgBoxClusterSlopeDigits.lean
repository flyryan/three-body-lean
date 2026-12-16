module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterSlopeSystem

/-! # Numerical test and separating coefficient -/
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
namespace Program
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
namespace Cluster

namespace Slope

def floors : Fin 9 → ℤ := ![18009051523,244884918,187370987,17521267,11714202116,
      1891624765,112767506,57001457,49619399]

def lastFloor : ℤ := -2933469638069

def Margins (j : Plan 9) : Prop :=
  (∀ i, reaches (10^9) (floors i) (j.region i)) ∧
  reaches (10^15) lastFloor (terminal j.region)

instance marginDec (j : Plan 9) : Decidable (Margins j) := by
  unfold Margins
  infer_instance

/-- Check both sides of the root test, then enclose the first difference. -/
structure Pass (j : Plan 9) : Prop where
  fits : j.Fits
  center : CenterOK j equations
  columns : ∀ k, ColumnOK j equations k
  margins : Margins j

structure Root (x : Point 9) : Prop where
  exact_eq : ∀ i, system x i=0
  coordinates : ∀ i, reached (10^9) (floors i) (x i)
  separation : reached (10^15) lastFloor (terminal x)

theorem find_root {j : Plan 9} (h : Pass j) :
    ∃ x, Root x := by
  obtain ⟨x,hx,hf⟩ := solve (by decide) h.fits h.center h.columns
  refine ⟨x,hf,fun i => reaches_sound (hx i) (h.margins.1 i),?_⟩
  apply reaches_sound _ h.margins.2
  exact fullGap_read sim_ball (lead_read sim_ball hx) (follow_read sim_ball hx) (le_refl 19)

end Slope

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space

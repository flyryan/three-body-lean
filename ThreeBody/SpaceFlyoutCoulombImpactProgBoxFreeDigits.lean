module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeMatch

/-! # Finite tests separating the two alternatives at degree 26 -/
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
namespace Free

def floors (side : Bool) : Fin 12 → ℤ :=
  if side then
    ![1284,1405321,505,19578786,999998988,7809296,497516573,437457249,222849948,
      129135708,87510616,6281315]
  else
    ![720009596,456148657,247026783,214921179,109054422,404209944,-210847718,
      34241455,807278007,-848081072,323268601,686105197]

def lastFloor (side : Bool) : ℤ := if side then -1288718 else 173867261744

def terminal {S : Type} [Engine S] (x : Fin 12 → S) :=
  halfBatch (firstInput x) 26 26 -ₚ halfBatch (secondInput x) 26 26

def Margins (j : Plan 12) (side : Bool) : Prop :=
  (∀ i, reaches (10^9) (floors side i) (j.region i)) ∧
  reaches (10^15) (lastFloor side) (terminal j.region)

instance marginDec (j : Plan 12) (side : Bool) : Decidable (Margins j side) := by
  unfold Margins
  infer_instance

/-- Full set of finite checks. -/
structure Pass (j : Plan 12) (side : Bool) : Prop where
  fits : j.Fits
  center : CenterOK j equations
  columns : ∀ k, ColumnOK j equations k
  margins : Margins j side

structure Root (side : Bool) (x : Point 12) : Prop where
  exact_eq : ∀ i, system x i=0
  coordinates : ∀ i, reached (10^9) (floors side i) (x i)
  separation : reached (10^15) (lastFloor side) (terminal x)

theorem find_root {j : Plan 12} {side : Bool} (h : Pass j side) :
    ∃ x, Root side x := by
  obtain ⟨x,hx,hf⟩ := solve (by decide) h.fits h.center h.columns
  refine ⟨x,hf,fun i => reaches_sound (hx i) (h.margins.1 i),?_⟩
  apply reaches_sound _ h.margins.2
  exact sim_ball.minus
    (sim_ball.halfAgree (first_read sim_ball hx) (by decide : 26≤26))
    (sim_ball.halfAgree (second_read sim_ball hx) (by decide : 26≤26))

end Free

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space

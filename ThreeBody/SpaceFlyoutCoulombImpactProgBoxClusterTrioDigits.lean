module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioSystem

/-! # Separating three eighteenth coefficients -/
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

namespace Trio

def floors (keep : Bool) : Fin 15 → ℤ :=
  if keep then
    ![13300685,26601370,3920671,7841342,91824459,48016487,46219562,52295225,
      7036186,31604203,10471163,14891716,4482460,-86581194,45473828]
  else
    ![12996155,25992311,4094338,8188677,91445418,47851819,46432034,52389250,
      7089872,17778195,11095278,17051788,6049708,-70755991,49045459]

def Margins (j : Plan 15) (keep : Bool) : Prop :=
  (∀ i, reaches (10^8) (floors keep i) (j.region i)) ∧
  reaches (10^6) (if keep then 200 else 176) (gap 18 18 (ia j.region) (ib j.region)) ∧
  reaches (10^6) (if keep then -175 else -101)
    (gap 18 18 (ia j.region) (ic keep j.region))

instance marginDec (j : Plan 15) (keep : Bool) : Decidable (Margins j keep) := by
  unfold Margins
  infer_instance

structure Pass (j : Plan 15) (keep : Bool) : Prop where
  fits : j.Fits
  center : CenterOK j (equations keep)
  columns : ∀ k, ColumnOK j (equations keep) k
  margins : Margins j keep

structure Root (keep : Bool) (x : Point 15) : Prop where
  exact_eq : ∀ i, system keep x i=0
  coordinates : ∀ i, reached (10^8) (floors keep i) (x i)
  gapAB : reached (10^6) (if keep then 200 else 176) (gap 18 18 (ia x) (ib x))
  gapAC : reached (10^6) (if keep then -175 else -101) (gap 18 18 (ia x) (ic keep x))

theorem find_root {j : Plan 15} {keep : Bool} (h : Pass j keep) :
    ∃ x, Root keep x := by
  obtain ⟨x,hx,hf⟩ := solve (by decide) h.fits h.center h.columns
  have ha := read_a sim_ball hx
  refine ⟨x,hf,fun i => reaches_sound (hx i) (h.margins.1 i),?_,?_⟩
  · apply reaches_sound _ h.margins.2.1
    exact gap_read sim_ball ha (read_b sim_ball hx) le_rfl
  apply reaches_sound _ h.margins.2.2
  exact gap_read sim_ball ha (read_c sim_ball hx keep) le_rfl

end Trio

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space

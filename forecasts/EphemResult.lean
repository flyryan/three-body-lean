module

public import Ephem.Dates
import BurrauKernel
import EphemTightJoin

/-! Actual separation bounds at six physical dates, including time ±1000.
Both ledgers below are discharged by kernel reductions. -/
@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
open Flyout (left right left_pos right_pos)

open Seven (masses)
open Search (realize point)

open Newton.Family (Box9)

theorem spatial (hp:Box9 (1/2^1200) Q Seven.initial) (hv:Box9 (1/2^1200) V 0):
    ∃! f,MaximalFlight masses Q V univ f ∧
      (∀ t,Newton.Apart (f t) (1/2500)) ∧
      Windows (rangeAt f) ∧ Windows (fun t=>rangeAt f (-t)) :=
  dates Newton.Radix.checked Newton.Radix.checkedFine hp hv

theorem rest :
    ∃! f,MaximalFlight masses Seven.initial 0 univ f ∧
      (∀ t,Newton.Apart (f t) (1/2500)) ∧
      Windows (rangeAt f) ∧ Windows (fun t=>rangeAt f (-t)) :=
  spatial (Box9.refl (by positivity) _) (Box9.refl (by positivity) _)

end Ephem

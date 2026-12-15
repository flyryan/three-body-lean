module

public import ThreeBody.SpaceFlyoutCoulombQuick

/-! # Exact recurrence decisions for nearly identical launches -/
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
open Enclosures hiding Point point
open Search (Positions Point point realize)
variable {p : Problem} {m : ℕ}


namespace Example
def normalKick (k : ℚ) : Problem :=
  ⟨1,1,1,1,(![0,24,0],![-1/2,0,0],![1/2,0,0]),(![0,1,k],0,0)⟩

def alongKick (k : ℚ) : Problem :=
  {normalKick k with V := (![k,1,0],0,0)}

def unequals (k : ℚ) : Problem :=
  {normalKick 0 with c := 1+k}

def onLine : Problem :=
  ⟨1,2,1,1,(![24,0,0],![-1/2,0,0],![1/2,0,0]),(![1,0,0],0,0)⟩

def tiny : ℚ := 1/2^100


def problems : List Problem :=
  [onLine,normalKick tiny,alongKick tiny,unequals tiny,normalKick 0,alongKick 0,
    unequals 0,{onLine with V:=0}]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem launch_cases :
    (problems.map fun p => quick p 0) =
      [some true,some true,some false,some false,some true,some true,some true,none] := by
  decide +kernel

theorem tilted : quick (normalKick tiny) 0 = some true := by
  exact congrArg (fun l : List (Option Bool) => (l.drop 1).headD none) launch_cases

theorem displaced : quick (alongKick tiny) 0 = some false := by
  exact congrArg (fun l : List (Option Bool) => (l.drop 2).headD none) launch_cases

theorem unequal : quick (unequals tiny) 0 = some false := by
  exact congrArg (fun l : List (Option Bool) => (l.drop 3).headD none) launch_cases

theorem resting : quick {onLine with V:=0} 0 = none := by
  exact congrArg (fun l : List (Option Bool) => (l.drop 7).headD none) launch_cases

end Example

end Tidal.LongRange

end ThreeBody.Space

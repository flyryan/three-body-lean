module

public import ThreeBody.SpatialFamilyTest
public import ThreeBody.SpatialTimingSeven

/-! # Two fixed boxes and a streaming implementation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

/-- The exponent fixes the half-width for every input coordinate.
The systems within this box can have different energies and momenta. -/
def box12 : Request :=
  ⟨1/2^256,12,841/100000,1/10^33,records,stops,Extended.clock12⟩

def box49 : Request :=
  ⟨1/2^736,49,1/2500,1/10^50,Extended.twentySeven,Extended.time49.cuts,Extended.clock49⟩

theorem radius12 : 0 < box12.radius ∧ box12.radius ≤ 1/65536 := by decide +kernel

theorem radius49 : 0 < box49.radius ∧ box49.radius ≤ 1/65536 := by decide +kernel

def Request.initial (j : Request) :=
  Tight.start (seed j.radius) j.marks j.cuts j.brackets

def Request.next (j : Request) := Tight.step gravityLaw (7*j.radius) j.floor

def Request.finish (j : Request) (s : Tight.State) : Option Box :=
  if 0 < j.radius ∧ j.radius ≤ 1/65536 then
    Tight.finish (seed j.radius) j.stop j.floor j.tolerance j.tolerance
      j.marks j.cuts j.brackets s
  else none

/-- Reading the file one step at a time gives the same acceptance test. -/
theorem replay (j : Request) (gs : List Panel) :
    (gs.foldlM j.next j.initial).bind j.finish = checkBox j gs := by
  change (gs.foldlM j.next j.initial).bind (fun s => j.finish s) = _
  unfold Request.finish
  by_cases h : 0 < j.radius ∧ j.radius ≤ 1/65536
  · simp only [checkBox, ite_eq_left h]
    rfl
  · simp only [checkBox, ite_eq_right h]
    cases gs.foldlM j.next j.initial <;> rfl

end Newton.Family

end ThreeBody.Space

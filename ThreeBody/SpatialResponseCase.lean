module

public import ThreeBody.SpatialFamilyCases
public import ThreeBody.SpatialResponseQuarter

/-! # A direct test of the prediction table for uncertain launches -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

def exact12 : Request :=
  ⟨1/2^256,12,841/100000,1/10^33,Nominal.list,stops,Extended.clock12⟩

theorem check12 : Surface.arranged exact12.marks exact12.cuts exact12.brackets = true := by
  decide +kernel

end Newton.Family

end ThreeBody.Space

module

public import ThreeBody.SpaceNewtonEventResult

/-! # Checking an actual first step for the spatial test in the kernel -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.FirstStep
open Enclosures.TestFlight (problem)
def step : Panel :=
  ⟨1080000000,1/10,29/10,1/4000,1/500,
   (([1080000000,108,-518400],[3240000000,0,-2378700],[0,108000]),
    ([-2160000000,-81,3388800],[-1080000000,0,518400],[0,-216000]),
    ([1080000000,0,-2400000],[-1080000000,0,1012500],[0,108000])),
    ([8640000],[40000000],[16875000])⟩

def test := verify (problem 1) (1/10) (29/10) (1/3000) (1/400) [step]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem checked : test.isSome = true := by decide +kernel

end Newton.FirstStep

end ThreeBody.Space

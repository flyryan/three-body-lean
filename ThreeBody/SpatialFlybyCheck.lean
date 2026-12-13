module

public import ThreeBody.SpatialTwoFlybys

/-! # Checking two close approaches directly by reduction in the kernel -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Flythrough

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem accepted : accepts = true := by decide +kernel

end Newton.Flythrough

end ThreeBody.Space

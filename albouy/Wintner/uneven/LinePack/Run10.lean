module

public import LinePack.Flat

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

def run10 : Flat :=
  ⟨10, 51, 23, (58,0,24), (3,37,12), (44,19,3)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem row10 : run10.check=true := by decide +kernel

end LinePack

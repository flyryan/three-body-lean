module

public import LinePack.Flat

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

def run38 : Flat :=
  ⟨38, 26, 4, (21,0,66), (46,27,27), (6,59,29)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem row38 : run38.check=true := by decide +kernel

end LinePack

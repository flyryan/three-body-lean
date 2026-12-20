module

public import LinePack.Flat

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

def run56 : Flat :=
  ⟨56, 40, 56, (6,0,6), (9,47,57), (51,9,44)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem row56 : run56.check=true := by decide +kernel

end LinePack

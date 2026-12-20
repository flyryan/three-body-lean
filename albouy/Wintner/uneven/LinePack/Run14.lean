module

public import LinePack.Half

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

def run14 : Half :=
  ⟨14, (52,29), (21,18,59), 13, (61,25), 57, (9,46,54),
    (33,66,12,33), (43,64,49,13,54)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem row14 : run14.check=true := by decide +kernel

end LinePack

module

public import LinePack.Half

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

def run52 : Half :=
  ⟨52, (5,36), (17,31,22), 57, (50,25), 18, (29,45,6),
    (27,15,49,20), (11,3,61,8,37)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem row52 : run52.check=true := by decide +kernel

end LinePack

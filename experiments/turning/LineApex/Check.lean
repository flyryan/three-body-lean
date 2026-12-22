module

public import LineApex.Data

@[expose] public section
namespace LineApex
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


/-- Check the edge keys as well as the signed determinant. -/
def certify := (endpoint plan 8).ok &&
  zeroTest (integer 73156608000 * volumeRow plan 8 - formula)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
theorem certificate : certify=true := by decide +kernel

end

end LineApex

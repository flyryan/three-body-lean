module

public import LineRecast.Singular

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


open LineGuard (F)

set_option maxHeartbeats 6000000
set_option maxRecDepth 6200

/-- Explicit checks of the short equation. -/
theorem jam0 : good false 0 (-8) := by
  unfold good rejects
  decide +kernel

theorem jam2 : good false 2 3 := by
  unfold good rejects
  decide +kernel

theorem jam4 : good false 4 (-8) := by
  unfold good rejects
  decide +kernel

theorem jamInf : good true 0 7 := by
  unfold good rejects
  decide +kernel

theorem jam7 : far (-7) 23 := by
  unfold far rejects
  decide +kernel

end

end LineRecast

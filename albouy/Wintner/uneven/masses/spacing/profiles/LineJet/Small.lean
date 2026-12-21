module

public import LineJet.Pattern

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

namespace Pattern
set_option maxRecDepth 2500
set_option maxHeartbeats 6000000

theorem half_six : checked half 3 six=true := by decide +kernel
theorem level_seven : checked level 4 flatSeven=true := by decide +kernel
theorem high_seven : checked high 4 seven=true := by decide +kernel

end Pattern

end LineJet

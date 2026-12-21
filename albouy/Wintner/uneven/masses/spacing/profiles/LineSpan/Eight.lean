module

public import LineSpan.Early

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open LineJet LineJet.Expr


set_option maxRecDepth 6500
set_option maxHeartbeats 20000000

def cubic :=
    rat 1153 16800 * atom 13^2 * atom 17 +
    rat (-7) 1200 * atom 13^2 * atom 19 +
    rat (-8527) 100800 * atom 13 * atom 17^2 +
    rat 253 15750 * atom 13 * atom 17 * atom 19 +
    rat (-13) 42000 * atom 13 * atom 19^2 +
    rat 4411 168000 * atom 17^3 +
    rat (-2209) 504000 * atom 17^2 * atom 19 +
    rat (-61) 252000 * atom 17 * atom 19^2 +
    rat 1 28000 * atom 19^3

theorem cubic_checked :
    lifted studyHalf 5 pt wt 3 cubic=true := by decide +kernel

end LineSpan

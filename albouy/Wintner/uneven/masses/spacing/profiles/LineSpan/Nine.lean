module

public import LineSpan.Early

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open LineJet LineJet.Expr


set_option maxRecDepth 6500
set_option maxHeartbeats 20000000

def quartic :=
    rat 42151 1411200 * atom 13^3 * atom 17 +
    rat (-163) 57600 * atom 13^3 * atom 19 +
    rat (-230809) 3528000 * atom 13^2 * atom 17^2 +
    rat 28327 2822400 * atom 13^2 * atom 17 * atom 19 +
    rat (-501) 1568000 * atom 13^2 * atom 19^2 +
    rat 351007 7056000 * atom 13 * atom 17^3 +
    rat (-317099) 28224000 * atom 13 * atom 17^2 * atom 19 +
    rat 863 1344000 * atom 13 * atom 17 * atom 19^2 +
    rat (-97) 4704000 * atom 13 * atom 19^3 +
    rat (-17419) 1344000 * atom 17^4 +
    rat 17851 7056000 * atom 17^3 * atom 19 +
    rat (-151) 4704000 * atom 17^2 * atom 19^2 +
    rat (-109) 28224000 * atom 17 * atom 19^3 +
    rat 1 2822400 * atom 19^4

theorem quartic_checked :
    lifted studyHalf 6 pt wt 4 quartic=true := by decide +kernel

end LineSpan

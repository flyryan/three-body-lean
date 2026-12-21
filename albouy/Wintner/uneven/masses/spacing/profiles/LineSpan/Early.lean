module

public import LineSpan.Lift

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open LineJet LineJet.Expr

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

def sixth :=
    rat 4 5 * atom 5^2 * atom 17 +
    rat (-1) 20 * atom 5^2 * atom 19 +
    rat 2 1 * atom 5 * atom 7 +
    rat (-2) 3 * atom 5 * atom 37

def seventh :=
    rat 373 800 * atom 5^3 * atom 13 * atom 17 +
    rat (-59) 2400 * atom 5^3 * atom 13 * atom 19 +
    rat (-17) 240 * atom 5^3 * atom 17^2 +
    rat 11 2400 * atom 5^3 * atom 17 * atom 19 +
    rat (-1) 2400 * atom 5^3 * atom 19^2 +
    rat 33 20 * atom 5^2 * atom 7 * atom 13 +
    rat 2 5 * atom 5^2 * atom 7 * atom 17 +
    rat (-1) 20 * atom 5^2 * atom 7 * atom 19 +
    rat (-43) 60 * atom 5^2 * atom 13 * atom 37 +
    rat 5 6 * atom 5^2 * atom 17 * atom 37 +
    rat (-1) 30 * atom 5^2 * atom 19 * atom 37 +
    rat 1 2 * atom 5^2 * atom 43 +
    rat 3 2 * atom 5 * atom 7^2 +
    rat 1 1 * atom 5 * atom 7 * atom 37 +
    rat (-1) 8 * atom 5 * atom 11 +
    rat 3 4 * atom 5 * atom 41

def pt :=
    rat (-2) 5 * atom 17 +
    rat 1 40 * atom 19

def wt :=
    rat (-31) 20 * atom 13 * atom 17 +
    rat 2 15 * atom 13 * atom 19 +
    rat 11 150 * atom 17^2 +
    rat 11 300 * atom 17 * atom 19 +
    rat (-7) 1200 * atom 19^2

theorem six_checked : verified studyHalf 3 sixth=true := by decide +kernel
theorem seven_checked : verified studyHalf 4 seventh=true := by decide +kernel

end LineSpan

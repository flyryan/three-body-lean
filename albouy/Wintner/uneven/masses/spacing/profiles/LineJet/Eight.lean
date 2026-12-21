module

public import LineJet.Pattern

@[expose] public section
noncomputable section
namespace LineJet.Pattern
open Expr

set_option maxRecDepth 3300
set_option maxHeartbeats 10000000

def high8 :=
   rat (-731) 1400 * atom 5^3 * atom 13 * atom 17 +
   rat (67) 6300 * atom 5^3 * atom 13 * atom 19 +
   rat (-853) 2520 * atom 5^3 * atom 17^2 +
   rat (113) 12600 * atom 5^3 * atom 17 * atom 19 +
   rat (1) 12600 * atom 5^3 * atom 19^2 +
   rat (-118) 135 * atom 5^2 * atom 7 * atom 13 +
   rat (-619) 630 * atom 5^2 * atom 7 * atom 17 +
   rat (29) 1890 * atom 5^2 * atom 7 * atom 19 +
   rat (-37) 135 * atom 5^2 * atom 13 * atom 37 +
   rat (23) 72 * atom 5^2 * atom 17 * atom 37 +
   rat (-7) 1080 * atom 5^2 * atom 19 * atom 37 +
   rat (19) 105 * atom 5^2 * atom 29 +
   rat (-8) 315 * atom 5^2 * atom 31 +
   rat (-2) 9 * atom 5^2 * atom 43 +
   rat (-2) 3 * atom 5 * atom 7^2 +
   rat (4) 9 * atom 5 * atom 7 * atom 37 +
   rat (1) 6 * atom 5 * atom 11 +
   rat (11) 45 * atom 5 * atom 41

theorem high8_check : checked high 5 high8=true := by decide +kernel

end LineJet.Pattern

module

public import LineJet.Pattern

@[expose] public section
noncomputable section
namespace LineJet.Pattern
open Expr

set_option maxRecDepth 3300
set_option maxHeartbeats 10000000

def level8 :=
   rat (59) 420 * atom 5^2 * atom 7 * atom 13 +
   rat (-19) 160 * atom 5^2 * atom 7 * atom 17 +
   rat (1) 1680 * atom 5^2 * atom 7 * atom 19 +
   rat (37) 840 * atom 5^2 * atom 13 * atom 37 +
   rat (-23) 448 * atom 5^2 * atom 17 * atom 37 +
   rat (1) 960 * atom 5^2 * atom 19 * atom 37 +
   rat (57) 2240 * atom 5^2 * atom 29 +
   rat (-1) 280 * atom 5^2 * atom 31 +
   rat (1) 28 * atom 5^2 * atom 43

theorem level8_check : checked level 5 level8=true := by decide +kernel

end LineJet.Pattern

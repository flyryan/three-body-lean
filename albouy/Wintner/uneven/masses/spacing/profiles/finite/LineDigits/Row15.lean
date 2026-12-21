module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r15_0 : test 15 676457349120 rule15 0 := by decide +kernel
theorem r15_1 : test 15 676457349120 rule15 1 := by decide +kernel
theorem r15_2 : test 15 676457349120 rule15 2 := by decide +kernel

end LineDigits

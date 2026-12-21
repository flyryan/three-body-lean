module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r20_0 : test 20 3760329766993920 rule20 0 := by decide +kernel
theorem r20_1 : test 20 3760329766993920 rule20 1 := by decide +kernel
theorem r20_2 : test 20 3760329766993920 rule20 2 := by decide +kernel

end LineDigits

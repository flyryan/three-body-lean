module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r18_0 : test 18 189253438930944 rule18 0 := by decide +kernel
theorem r18_1 : test 18 189253438930944 rule18 1 := by decide +kernel
theorem r18_2 : test 18 189253438930944 rule18 2 := by decide +kernel

end LineDigits

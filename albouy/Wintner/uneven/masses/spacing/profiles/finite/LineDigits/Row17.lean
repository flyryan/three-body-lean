module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r17_0 : test 17 42056319762432 rule17 0 := by decide +kernel
theorem r17_1 : test 17 42056319762432 rule17 1 := by decide +kernel
theorem r17_2 : test 17 42056319762432 rule17 2 := by decide +kernel

end LineDigits

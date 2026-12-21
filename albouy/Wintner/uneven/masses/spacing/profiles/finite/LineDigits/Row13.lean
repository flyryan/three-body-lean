module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r13_0 : test 13 94220845056 rule13 0 := by decide +kernel
theorem r13_1 : test 13 94220845056 rule13 1 := by decide +kernel
theorem r13_2 : test 13 94220845056 rule13 2 := by decide +kernel

end LineDigits

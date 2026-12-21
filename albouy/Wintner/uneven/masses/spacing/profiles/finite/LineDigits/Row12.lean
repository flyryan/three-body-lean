module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r12_0 : test 12 6643777536 rule12 0 := by decide +kernel
theorem r12_1 : test 12 6643777536 rule12 1 := by decide +kernel
theorem r12_2 : test 12 6643777536 rule12 2 := by decide +kernel

end LineDigits

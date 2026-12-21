module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r19_0 : test 19 846074197573632 rule19 0 := by decide +kernel
theorem r19_1 : test 19 846074197573632 rule19 1 := by decide +kernel
theorem r19_2 : test 19 846074197573632 rule19 2 := by decide +kernel

end LineDigits

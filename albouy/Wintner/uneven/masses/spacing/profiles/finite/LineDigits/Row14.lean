module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r14_0 : test 14 439697276928 rule14 0 := by decide +kernel
theorem r14_1 : test 14 439697276928 rule14 1 := by decide +kernel
theorem r14_2 : test 14 439697276928 rule14 2 := by decide +kernel

end LineDigits

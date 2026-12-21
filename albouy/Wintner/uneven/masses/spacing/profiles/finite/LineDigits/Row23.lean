module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r23_0 : test 23 320459260985081856 rule23 0 := by decide +kernel
theorem r23_1 : test 23 320459260985081856 rule23 1 := by decide +kernel
theorem r23_2 : test 23 320459260985081856 rule23 2 := by decide +kernel

end LineDigits

module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r9_0 : test 9 169869312 rule9 0 := by decide +kernel
theorem r9_1 : test 9 169869312 rule9 1 := by decide +kernel
theorem r9_2 : test 9 169869312 rule9 2 := by decide +kernel

end LineDigits

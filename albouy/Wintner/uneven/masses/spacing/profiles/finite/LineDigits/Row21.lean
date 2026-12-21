module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r21_0 : test 21 5541538603991040 rule21 0 := by decide +kernel
theorem r21_1 : test 21 5541538603991040 rule21 1 := by decide +kernel
theorem r21_2 : test 21 5541538603991040 rule21 2 := by decide +kernel

end LineDigits

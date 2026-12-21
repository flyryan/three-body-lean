module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r22_0 : test 22 73148309572681728 rule22 0 := by decide +kernel
theorem r22_1 : test 22 73148309572681728 rule22 1 := by decide +kernel
theorem r22_2 : test 22 73148309572681728 rule22 2 := by decide +kernel

end LineDigits

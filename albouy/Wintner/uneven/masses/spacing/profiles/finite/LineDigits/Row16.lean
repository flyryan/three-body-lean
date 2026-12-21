module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r16_0 : test 16 9277129359360 rule16 0 := by decide +kernel
theorem r16_1 : test 16 9277129359360 rule16 1 := by decide +kernel
theorem r16_2 : test 16 9277129359360 rule16 2 := by decide +kernel

end LineDigits

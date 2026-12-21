module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r11_0 : test 11 4152360960 rule11 0 := by decide +kernel
theorem r11_1 : test 11 4152360960 rule11 1 := by decide +kernel
theorem r11_2 : test 11 4152360960 rule11 2 := by decide +kernel

end LineDigits

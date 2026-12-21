module

public import LineDigits.Rows

@[expose] public section
namespace LineDigits
open Polynomial

open Pack LineLanes.Data

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem r10_0 : test 10 2548039680 rule10 0 := by decide +kernel
theorem r10_1 : test 10 2548039680 rule10 1 := by decide +kernel
theorem r10_2 : test 10 2548039680 rule10 2 := by decide +kernel

end LineDigits

module

public import EqualStep.LevelForm

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Level.Check6
def panel : Site := ⟨2^171,[5,7,11]⟩
def m := unit panel 1
def y := unit panel 5
def x := unit panel 35
def z := unit panel 385
def preset := body panel m z x y
def answer := mulQ panel (-343) 10
  (probe panel m x y 2 (quad panel x y (power panel m 2) z j6v00 [] [] [] [] []))

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem valid : expected panel preset 4 answer=true := by decide +kernel
end Level.Check6

end EqualStep.Pack

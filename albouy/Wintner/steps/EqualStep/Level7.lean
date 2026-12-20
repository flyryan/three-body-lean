module

public import EqualStep.LevelForm

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Level.Check7
def panel : Site := ⟨2^203,[6,8,17]⟩
def m := unit panel 1
def y := unit panel 6
def x := unit panel 48
def z := unit panel 816
def preset := body panel m z x y
def answer := mulQ panel (-343) 7200
  (probe panel m x y 1 (quad panel x y (power panel m 2) z j7v00 j7v10 [] [] [] []))

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem valid : expected panel preset 5 answer=true := by decide +kernel
end Level.Check7

end EqualStep.Pack

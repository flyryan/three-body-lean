module

public import EqualStep.LevelForm

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Level.Check9
def panel : Site := ⟨2^267,[8,10,23]⟩
def m := unit panel 1
def y := unit panel 8
def x := unit panel 80
def z := unit panel 1840
def preset := body panel m z x y
def answer := mulQ panel 49 74649600
  (probe panel m x y 1 (quad panel x y (power panel m 2) z j9v00 j9v10 j9v01 j9v20 j9v11 []))

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem valid : expected panel preset 7 answer=true := by decide +kernel
end Level.Check9

end EqualStep.Pack

module

public import EqualStep.LevelForm

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Level.Check8
def panel : Site := ⟨2^235,[7,9,17]⟩
def m := unit panel 1
def y := unit panel 7
def x := unit panel 63
def z := unit panel 1071
def preset := body panel m z x y
def answer := mulQ panel 49 172800
  (probe panel m x y 2 (quad panel x y (power panel m 2) z j8v00 j8v10 j8v01 [] [] []))

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem valid : expected panel preset 6 answer=true := by decide +kernel
end Level.Check8

end EqualStep.Pack

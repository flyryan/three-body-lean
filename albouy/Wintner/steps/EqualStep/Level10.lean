module

public import EqualStep.LevelForm

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Level.Check10
def panel : Site := ⟨2^290,[9,11,23]⟩
def m := unit panel 1
def y := unit panel 9
def x := unit panel 99
def z := unit panel 2277
def preset := body panel m z x y
def answer := mulQ panel (-7) 2687385600
  (probe panel m x y 2 (quad panel x y (power panel m 2) z j10v00 j10v10 j10v01 j10v20 j10v11 j10v02))

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem valid : expected panel preset 8 answer=true := by decide +kernel
end Level.Check10

end EqualStep.Pack

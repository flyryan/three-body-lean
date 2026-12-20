module

public import EqualStep.Inclined

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Inclined.Check7

def panel : Site := ⟨2^400,[14,6]⟩
def m := unit panel 1
def x := unit panel 84
def pitch := mapQ panel m x pitchLaw
def norm := unit panel 14
def preset := body panel m x pitch norm
def answer := mulQ panel (-19795) 96 (times panel (base panel m x) (sub norm (mapQ panel m x normLaw)))

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem ok : expected panel preset 5 answer=true := by decide +kernel

end Inclined.Check7

end EqualStep.Pack

module

public import EqualStep.Inclined

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Inclined.Check8

def panel : Site := ⟨2^576,[35]⟩
def m := unit panel 1
def x := unit panel 35
def pitch := mapQ panel m x pitchLaw
def norm := mapQ panel m x normLaw
def preset := body panel m x pitch norm
def answer := mulQ panel (-37) 8973964339200 (times panel (base panel m x) (mat panel m x row8))

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem ok : expected panel preset 6 answer=true := by decide +kernel

end Inclined.Check8

end EqualStep.Pack

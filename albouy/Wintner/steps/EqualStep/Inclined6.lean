module

public import EqualStep.Inclined

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Inclined.Check6

def panel : Site := ⟨2^384,[5,6,5]⟩
def m := unit panel 1
def x := unit panel 150
def pitch := unit panel 5
def norm := unit panel 30
def preset := body panel m x pitch norm
def answer := mulQ panel 19795 12 (times panel (base panel m x) (sub pitch (mapQ panel m x pitchLaw)))

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem ok : expected panel preset 4 answer=true := by decide +kernel

end Inclined.Check6

end EqualStep.Pack

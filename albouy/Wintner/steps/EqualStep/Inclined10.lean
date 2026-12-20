module

public import EqualStep.Inclined

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Inclined.Check10

def panel : Site := ⟨2^576,[35]⟩
def m := unit panel 1
def x := unit panel 35
def pitch := mapQ panel m x pitchLaw
def norm := mapQ panel m x normLaw
def preset := body panel m x pitch norm
def answer := mulQ panel (-37) 2386134398851356819456000 (times panel (base panel m x) (mat panel m x row10))

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
theorem ok : expected panel preset 8 answer=true := by decide +kernel

end Inclined.Check10

end EqualStep.Pack

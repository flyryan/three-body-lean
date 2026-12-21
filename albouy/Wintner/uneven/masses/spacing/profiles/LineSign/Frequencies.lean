module

public import LineSign.Weights
public import LineSign.Primitives

@[expose] public section
namespace LineSign

namespace Pencil
open Scheme
set_option maxHeartbeats 1900000
set_option maxRecDepth 3400

def lTop := ((M 0).first-(M 0).next)*gap
def lBot := lift
theorem lValue : validate 77 Core.slow lTop lBot=true := by decide +kernel
def l := exactForm 77 Core.slow lTop lBot lValue

def nTop := -diff (M 1)
def nBot := p*lift
theorem nValue : validate 110 Core.inner nTop nBot=true := by decide +kernel
def n := exactForm 110 Core.inner nTop nBot nValue

def kTop := trace 0-lift*(l+n)
def kBot := lift
theorem kValue : validate 88 Core.last kTop kBot=true := by decide +kernel
def k := exactForm 88 Core.last kTop kBot kValue

end Pencil

end LineSign

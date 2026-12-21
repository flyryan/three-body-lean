module

public import LineSign.Transverse

@[expose] public section
namespace LineSign

namespace Pencil
open Scheme
set_option maxHeartbeats 1900000
set_option maxRecDepth 3400

def r := raw Core.third

def r4Top := pair (M 4)*r
def r4Bot := pair (M 3)*step
theorem r4Value : validate 186 Core.fourth r4Top r4Bot=true := by decide +kernel
def r4 := exactForm 186 Core.fourth r4Top r4Bot r4Value

def r5Top := pair (M 5)*r
def r5Bot := pair (M 3)*step^2
theorem r5Value : validate 217 Core.fifth r5Top r5Bot=true := by decide +kernel
def r5 := exactForm 217 Core.fifth r5Top r5Bot r5Value

def r6Top := pair (M 6)*r
def r6Bot := pair (M 3)*step^3
theorem r6Value : validate 250 Core.sixth r6Top r6Bot=true := by decide +kernel
def r6 := exactForm 250 Core.sixth r6Top r6Bot r6Value

end Pencil

end LineSign

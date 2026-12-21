module

public import LineSign.Frequencies

@[expose] public section
namespace LineSign

namespace Pencil
open Scheme
set_option maxHeartbeats 1900000
set_option maxRecDepth 3400

def zTop := ((M 1).next-(M 1).first)*gap
def zBot := lift*step
theorem zValue : validate 110 Core.pull zTop zBot=true := by decide +kernel
def z := exactForm 110 Core.pull zTop zBot zValue

def hTop := -diff (M 2)
def hBot := p*lift*step
theorem hValue : validate 134 Core.shear hTop hBot=true := by decide +kernel
def h := exactForm 134 Core.shear hTop hBot hValue

def jTop := trace 1+lift*step*(z-h)
def jBot := lift*step
theorem jValue : validate 107 Core.spin jTop jBot=true := by decide +kernel
def j := exactForm 107 Core.spin jTop jBot jValue

def ntTop := ((M 2).first-(M 2).next)*gap
def ntBot := lift*step^2
theorem ntValue : validate 141 Core.second ntTop ntBot=true := by decide +kernel
def nt := exactForm 141 Core.second ntTop ntBot ntValue

end Pencil

end LineSign

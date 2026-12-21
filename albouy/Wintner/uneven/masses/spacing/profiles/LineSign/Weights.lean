module

public import LineSign.Spacing

@[expose] public section
namespace LineSign

namespace Pencil
open Scheme
set_option maxHeartbeats 1900000
set_option maxRecDepth 3400

def tu := diff (force weights 0)
def om := diff (force products 0)
theorem tEntry : validate 60 Entry.tau tu p=true := by decide +kernel
theorem wEntry : validate 72 Entry.omega om p=true := by decide +kernel
def t := exactForm 60 Entry.tau tu p tEntry
def w := exactForm 72 Entry.omega om p wEntry

def factor := 4*(1+u)*(u+v)*v^3*u^3
def rays : Row := ⟨
  -weights.first*w,
  weights.next*(a*t-w),
  weights.third*(dTop*t-w),
  weights.last*(K*f*t-w)⟩

theorem firstEntry : validate 76 Entry.ma rays.first factor=true := by decide +kernel
theorem nextEntry : validate 76 Entry.mb rays.next factor=true := by decide +kernel
theorem thirdEntry : validate 76 Entry.mc rays.third factor=true := by decide +kernel
theorem lastEntry : validate 76 Entry.md rays.last factor=true := by decide +kernel

def m : Row := ⟨
  exactForm 76 Entry.ma rays.first factor firstEntry,
  exactForm 76 Entry.mb rays.next factor nextEntry,
  exactForm 76 Entry.mc rays.third factor thirdEntry,
  exactForm 76 Entry.md rays.last factor lastEntry⟩

def M := force m

/-- Trace of the signed linear operator X ↦ ∑ mⱼ(Xᵢ-Xⱼ)/dᵢⱼ³ times the nth slope power,
    multiplied by gap^(3+n). -/
def trace (n : ℕ) :=
  (m.first+m.next)*gap*e01 n+
  (m.first+m.third)*(u*v*(u+v)*(1+u+v))*e02 n+
  (m.first+m.last)*height*e03 n+
  (m.next+m.third)*(v*(1+u)*(u+v)*(1+u+v))*e12 n+
  (m.next+m.last)*(u*v*(1+u)*(1+u+v))*e13 n+
  (m.third+m.last)*(u*(1+u)*(u+v)*(1+u+v))*e23 n

end Pencil

end LineSign

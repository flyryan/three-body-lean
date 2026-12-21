module

public import LineSign.Residual

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open LineSign LineSign.Pencil LineSign.Scheme
set_option maxHeartbeats 3700000
set_option maxRecDepth 4000

/-- Force on the last coordinate vector, cleared with one extra gap
power relative to the force on the position vector. -/
def wall (b : ℕ) : Pencil.Row :=
  let x := height*e03 b
  let y := u*v*(1+u)*(1+u+v)*e13 b
  let z₀ := u*(1+u)*(u+v)*(1+u+v)*e23 b
  ⟨m.last*x, m.last*y, m.last*z₀, -(m.first*x+m.next*y+m.third*z₀)⟩

def determinant := (v-1)*t*r*gap^4*
  (weights.first*weights.next*weights.third*weights.last)

theorem center : cancels 95 (diff (M 0))=true := by decide +kernel
theorem even0 : cancels 128 (pair (M 0))=true := by decide +kernel
theorem even1 : cancels 149 (pair (M 1))=true := by decide +kernel
theorem even2 : cancels 176 (pair (M 2))=true := by decide +kernel
theorem odd3 : cancels 210 (pair (M 3)-determinant)=true := by decide +kernel
theorem edge0 : cancels 144 (pair (wall 0)+p*lift*k)=true := by decide +kernel
theorem edge1 : cancels 168 (pair (wall 1)+p*lift*step*j)=true := by decide +kernel

end LineBridge

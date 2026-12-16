module

public import ThreeBody.SpaceSturmPanel

/-! # Small computations with repeated roots -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

namespace Probes

/-- Count all, nonnegative, positive, and two classes of nonnegative
roots distinguished by a quotient with possible zero divisor. -/
def counts (p : Row) : List ℤ :=
  let x : Residue p := .coord
  let q := (x^2-2)⁻¹
  let b := Panel.start p
  let g : Gate p := ⟨.nonnegative,x⟩
  [b.size,(b.step g).size,(b.sweep [g,⟨.positive,x⟩]).size,
    (b.sweep [g,⟨.vanish,q⟩]).size,(b.sweep [g,g,⟨.positive,-q⟩]).size]

set_option maxHeartbeats 2400000 in
/-- Both irrational roots of the denominator occur twice here.
The middle root is also repeated. -/
theorem repeated : counts [0,0,4,0,-4,0,1] = [3,2,1,1,1] := by decide +kernel

theorem nonsingular : counts [0,0,-1,0,1] = [3,2,1,0,2] := by decide +kernel

theorem trivial : counts [] = [0,0,0,0,0] := by decide +kernel

end Probes

end ThreeBody.Space.RootSigns

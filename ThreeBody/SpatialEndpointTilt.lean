module

public import ThreeBody.SpatialEndpointLine

/-! # A force test that detects a displacement of one part in ten to the fortieth -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.Tilt

/-- Changing one coordinate by this amount breaks the symmetry. -/
def tiny : ℚ := 1 / 10^40

def plane (a : ℚ) : Problem :=
  ⟨2,3,5,1,(![1,1,a],![1,0,1],![0,1,1]),(![3,-4,7],![3,-4,7],![3,-4,7])⟩

theorem leftValid : (plane 0).Valid := by decide +kernel
theorem rightValid : (plane tiny).Valid := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem left :
    (plane 0).boundTest leftValid = some true ∧ (plane 0).spin leftValid = false := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem right :
    (plane tiny).boundTest rightValid = some false ∧
    (plane tiny).spin rightValid = false ∧
    ((plane tiny).parameters rightValid).radial (plane tiny).X (plane tiny).V = true := by
  decide +kernel

theorem continues {D : Set ℝ} {f : ℝ → Triple3}
    (H : (plane tiny).Flight rightValid D f) :
    (plane tiny).boundTime rightValid ∈ D := by
  exact (((plane tiny).boundTest_spec rightValid H).2.2.mp right.1).2

end Enclosures.Tilt

end ThreeBody.Space

module

public import ThreeBody.SpatialCertifiedTime

/-! # A zero-angular-momentum example and a boundary of the test -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

namespace TestWindow

/-- Three unit masses on a line, with the outer two at unit distance from the middle. -/
def line : Problem :=
  ⟨1,1,1,4/5,(![-1,0,0],![0,0,0],![1,0,0]),(0,0,0)⟩

theorem valid : line.Valid := by decide +kernel

theorem spin_zero : line.spin valid = false := by
  rw [Problem.spin,Exact.Parameters.hasSpin]
  simp [line,Exact.Parameters.spin,Exact.l,Exact.r,Exact.f]

set_option maxHeartbeats 800000 in
theorem positive : line.protectedTime valid (99/100) = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem at_limit : line.protectedTime valid 1 = false := by decide +kernel

theorem on_interval (ε : ℚ) (he : 0 < ε) :
    let T : ℚ := 99/100
    Horizon.Shared.Serves line valid T ε
      (Horizon.Shared.directionalPlan line valid T (Horizon.Shared.estimated line valid T) ε) :=
  line.protected_table valid _ positive he

end TestWindow

end ThreeBody.Space.Enclosures

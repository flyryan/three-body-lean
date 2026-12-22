import RayKernelsFinal

/-! Compute the six interacting mass coefficients in the ordered diagram. -/
namespace Three.RayMass
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayKernel RayKernels StraightRows
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} 

def A (m : Data) (x y : ℝ) := StraightRows.left m.m₁ m.m₂ m.m₃ x y
def B (m : Data) (x y : ℝ) := StraightRows.right m.m₁ m.m₂ m.m₃ x y

lemma positive (m : Data) (hx : 0<x) (hy : 0<y) :
    0 < A m x y ∧ 0 < B m x y := by
  have a:=m.h₁
  have b:=m.h₂
  have c:=m.h₃
  unfold A B StraightRows.left StraightRows.right
  constructor <;> positivity

lemma entries_xy (m : Data) (x y : ℝ) :
    table m x y .x .y = -A m x y ∧ table m x y .y .x = B m x y ∧
    table m x y .y .z = -B m x y ∧ table m x y .z .y = A m x y-B m x y ∧
    table m x y .z .x = A m x y-B m x y ∧ table m x y .x .z = A m x y := by
  simp only [RayKernel.table,RayFrame.weight,RayFrame.entries,coupling,Data.leftMass,Data.rightMass,
    A,B,StraightRows.left,StraightRows.right]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

end
end Three.RayMass

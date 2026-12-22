import RayKernelRead

/-! Write the two projections as sums over all ordered edge pairs. -/
namespace Three.RayKernel
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce RayChange
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a c u r A B : ℝ}

def totalN (m : Data) (x y : ℝ) (D H p : Edge → ℝ) (i j : Edge) :=
  transverse (D i) (D j) (H i) (H j) (table m x y i j) (p i) (p j)

def totalL (m : Data) (x y : ℝ) (D H : Edge → ℝ) (i j : Edge) :=
  straight (D i) (D j) (H i) (H j) (table m x y i j)

theorem expandN (m : Data) (x y : ℝ) (D H p : Edge → ℝ) :
    across m D H p x y=bundle (totalN m x y D H p) := by
  rw [across,←group]
  exact congrArg tri (funext (fun i=>normal_row m x y i D H p))

theorem expandL (m : Data) (x y : ℝ) (D H : Edge → ℝ) :
    RayChange.parallel m D H x y=bundle (totalL m x y D H) := by
  rw [RayChange.parallel,←group]
  exact congrArg tri (funext (fun i=>line_row m x y i D H))

end
end Three.RayKernel

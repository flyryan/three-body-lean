import RayChangeFinal

/-! The two ordered kernels before pairing or removing the diagonal. -/
namespace Three.RayKernel
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce RayChange
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a c u r A B : ℝ}

def transverse (x y u r A f h : ℝ) :=
  A/x^3 * (h/(y^3*(2*r^2))/(2*u^2) - 1/(y^2*r)*f/(x*u^3))

def straight (x y u r A : ℝ) :=
  A/x^3 * (1/(y^2*r)/u^2)

def table (m : Data) (x y : ℝ) (i j : Edge) :=
  RayFrame.weight m x y i * entries m i j

lemma normal_row (m : Data) (x y : ℝ) (i : Edge) (D H p : Edge → ℝ) :
    RayFrame.weight m x y i/D i^3 * RayForce.mixed m D H p i =
    tri (fun j=>transverse (D i) (D j) (H i) (H j) (table m x y i j) (p i) (p j)) := by
  unfold RayForce.mixed sideSum radialSum tri transverse table
  ring

lemma line_row (m : Data) (x y : ℝ) (i : Edge) (D H : Edge → ℝ) :
    RayFrame.weight m x y i/D i^3 * (radialSum m D H i / H i^2) =
    tri (fun j=>straight (D i) (D j) (H i) (H j) (table m x y i j)) := by
  unfold radialSum tri straight table
  ring

def bundle (L : Edge → Edge → ℝ) :=
  ((L .x .y + L .y .x) + (L .y .z + L .z .y) + (L .z .x + L .x .z)) +
    (L .x .x + L .y .y + L .z .z)

lemma group (L : Edge → Edge → ℝ) : tri (fun i=>tri (L i))=bundle L := by
  unfold tri bundle
  ring

end
end Three.RayKernel

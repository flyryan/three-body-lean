import RayForceFinal

/-! One longitudinal reading and the transverse derivative with the coupling removed. -/
namespace Three.RayChange
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} 

def across (m : Data) (D H p : Edge → ℝ) (x y : ℝ) :=
  tri fun i=>weight m x y i/D i^3 * RayForce.mixed m D H p i

def parallel (m : Data) (D H : Edge → ℝ) (x y : ℝ) :=
  tri fun i=>weight m x y i/D i^3 * (radialSum m D H i / H i^2)

def measured (m : Data) (v : Point) (g : ℝ) (n : V ℝ) (x y : ℝ) (q : Point) :=
  difference n x y (OpenRegular.field m v g (q,OpenImpulse.U m v g q))

theorem value (k : RayFrame.On e D H v q) (m : Data) (g x y : ℝ) :
    measured m v g e x y q = g^2*parallel m D H x y := by
  have h (i : Edge) :
      g*weight m x y i/D i^3 * (e ⋆₃ diff v q i (OpenImpulse.U m v g q)) =
      -g^2*(weight m x y i/D i^3 * (radialSum m D H i/H i^2)) := by
    rw [inward k]
    ring
  rw [measured,correction k,parallel]
  simp only [tri,h]
  ring

end
end Three.RayChange

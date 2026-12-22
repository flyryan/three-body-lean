import RayKernelFinal

/-! Equal indices produce only a pure third or fourth power. -/
namespace Three.RayKernels
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayKernel PoleTerm PoleRule PolePair
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a c r A B u h k : ℝ}

def dn (x C u : ℝ) := -3*C*u/(4*x^6)
def dl (x C : ℝ) := C/x^5

lemma diagN (gx : 0<x) (f : 0<s+a) (A u : ℝ) :
    RayKernel.transverse x x (s+a) (s+a) A u u = dn x A u * mono a 4 s := by
  unfold RayKernel.transverse dn mono
  field_simp
  ring

lemma diagL (gx : 0<x) (f : 0<s+a) (A : ℝ) :
    straight x x (s+a) (s+a) A = dl x A * mono a 3 s := by
  unfold straight dl mono
  field_simp

end
end Three.RayKernels

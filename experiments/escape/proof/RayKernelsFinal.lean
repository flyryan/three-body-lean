import RayKernelsSingle

/-! Off the diagonal the two orientations combine to the rational kernels. -/
namespace Three.RayKernels
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayKernel PoleTerm PoleRule PolePair
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a c r A B u h k : ℝ}

lemma bothN (gx : 0<x) (gy : 0<y) (f : 0<s+a) (g : 0<s+c) (A B u h : ℝ) :
    RayKernel.transverse x y (s+a) (s+c) A u h + RayKernel.transverse y x (s+c) (s+a) B h u =
      PoleEdge.cross a c x y A B u h s := by
  unfold RayKernel.transverse PoleEdge.cross pair term
  simp only [zero_mul,add_zero]
  field_simp
  ring

lemma bothL (gx : 0<x) (gy : 0<y) (f : 0<s+a) (g : 0<s+c) (A B : ℝ) :
    straight x y (s+a) (s+c) A + straight y x (s+c) (s+a) B =
      PoleEdge.line a c x y A B s := by
  unfold straight PoleEdge.line pair term
  simp only [zero_mul,zero_add]
  field_simp

end
end Three.RayKernels

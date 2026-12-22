import RayVisibilityFinal

/-! The exterior product at a collinear velocity has a transverse first differential. -/
namespace Three.RayAngle
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce RayChange RayMass RayTest RayCenter
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a u c : ℝ} {f : ℝ → ℝ} 

def read (v : Point) (n e : V ℝ) : MixedRead.Test v :=
  FlightAngle.test (n ×₃ e) v

lemma gram (n e u v : V ℝ) :
    (n ×₃ e) ⋆₃ (u ×₃ v) = (n ⋆₃ u)*(e ⋆₃ v) - (n ⋆₃ v)*(e ⋆₃ u) := by
  simp [dot3,cross]
  ring

theorem linear (r : Ordered v e x y) (h : n ⋆₃ e=0) :
    (read v n e).linear = RayFrame.difference n x y := by
  apply LinearMap.ext
  intro Y
  change (n ×₃ e) ⋆₃ FlightAngle.delta v Y = _
  rw [FlightAngle.delta,r.first,r.second,dot_add,gram,gram,
    dot_mul,dot_mul,dot_mul,dot_mul,h,r.unit,apply_difference]
  ring

lemma zero {Y : Point} (k : pole Y=0) :
    (read v n e).value Y=0 := by
  change (n ×₃ e) ⋆₃ pole Y=0
  rw [k]
  simp [dot3]

lemma collinear (r : Ordered v e x y) : pole v=0 := by
  rw [pole,r.first,r.second,scaled_cross,cross_scaled]
  have he : e ×₃ e=0 := by funext i;fin_cases i <;> simp [cross,mul_comm]
  rw [he,smul_zero,smul_zero]

end
end Three.RayAngle

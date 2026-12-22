import OpenHeightsFinal

/-! Scalar identities valid even at zero width on the outgoing region. -/
namespace Three.OpenTilt
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


lemma tilt (p : Apart v) (e : Ahead v q) (i : Edge) :
    ExitImpulse.tilt v q i = OpenImpulse.factor v q i * liftSq v q i := by
  have h := (e.pos p i).ne'
  have j := (add_pos (e.pos p i) (e i)).ne'
  have u := size_sq v q i
  rw [ExitImpulse.tilt,OpenImpulse.factor,show liftSq v q i =
    size v q i ^ 2 - center v q i ^ 2 by linarith only [u]]
  field_simp
  ring

lemma scalar {r t l : ℝ} (n : r ≠ 0) (u : r+t ≠ 0) (z : r^2=t^2+l) (c f : ℝ) :
    -(((r*(r+t))⁻¹)^2) * ((2*r+t) * (r⁻¹ * (t*c+f)) + r*c) * l =
      r⁻¹^3 * (t*f-l*c) - (r*(r+t))⁻¹ * (2*f) := by
  rw [show l=r^2-t^2 by linarith only [z]]
  field_simp
  ring

lemma factor_rate (p : Apart v) (e : Ahead v q) (i : Edge) (Y : Point) :
    rateB v q i Y * liftSq v q i =
    (size v q i)⁻¹^3 * (center v q i * radial v q i Y - liftSq v q i * center v Y i)
       - OpenImpulse.factor v q i * (2 * radial v q i Y) := by
  exact scalar (e.pos p i).ne' (add_pos (e.pos p i) (e i)).ne' (size_sq v q i)
    (center v Y i) (radial v q i Y)

end
end Three.OpenTilt

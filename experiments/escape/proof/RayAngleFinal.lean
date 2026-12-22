import RayAngleGeometry

/-! Reflection across the plane perpendicular to the reading direction fixes the reference arc. -/
namespace Three.RayAngle
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce RayChange RayMass RayTest RayCenter
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a u c : ℝ} {f : ℝ → ℝ} 

lemma fixed (v : Point) (e : V ℝ) (k : ExitMirror.turn n Y=Y) :
    (read v n e).value Y=0 := by
  change (n ×₃ e) ⋆₃ pole Y=0
  by_cases j : n=0
  · rw [j,zero_cross]
    simp [dot3]
  obtain ⟨t,f⟩:=ExitNormal.axis j k
  rw [f,dot_mul,cross_dot_l,mul_zero]

lemma stays (r : Ordered v e x y) (j : n≠0) (h : n ⋆₃ e=0) :
    ExitMirror.turn n v=v := by
  apply (ExitNormal.sides j).mpr
  rw [r.first,r.second,mul_dot,mul_dot,dot_comm e,h,mul_zero,mul_zero]
  exact ⟨rfl,rfl⟩

lemma nonzero (k : RayFrame.pos n b .x ≠ 0 ∨ RayFrame.pos n b .y ≠ 0) :
    n ≠ 0 := by
  rintro rfl
  simp [RayFrame.pos,dot3] at k

end
end Three.RayAngle

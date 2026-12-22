import RayPieceSite

/-! On a forward ray the derivative of the radius equals the longitudinal rate. -/
namespace Three.RayPiece
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology 
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} 

lemma Site.project (u : Site e d T v q i) (Y : Point) :
    center v Y i = (e ⋆₃ edgeAt Y i)/d := by
  rw [center,cov,u.move,mul_dot,u.speed2]
  have h:=u.gap
  field_simp

lemma Site.zero (u : Site e d T v q i) :
    impact v i q=0 := by rw [impact_apply,u.long,u.place,sub_self]

lemma Site.r (u : Site e d T v q i) (Y : Point) :
    rateR v q i Y = (e ⋆₃ edgeAt Y i)/d := by
  rw [rateR_apply,u.place,u.move,mul_dot,mul_dot,u.radius,u.speed2]
  have h:=u.gap
  have k:=u.ahead
  field_simp

lemma Site.factor (u : Site e d T v q i) :
    OpenImpulse.factor v q i=1/(2*T^2) := by
  rw [OpenImpulse.factor,u.radius,u.long,one_div]
  congr 1
  ring

lemma Site.rb (u : Site e d T v q i) (Y : Point) :
    rateB v q i Y = -(e ⋆₃ edgeAt Y i)/(d*T^3) := by
  simp only [rateB,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,u.factor,u.r,
    u.radius,u.long]
  change _ * (_ + T * center v Y i) = _
  rw [u.project]
  have h:=u.gap
  have k:=u.ahead
  field_simp
  ring

end
end Three.RayPiece

import RayPieceRate

/-! Longitudinal and transverse impulse readings at a radial edge. -/
namespace Three.RayPiece
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology 
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} 

lemma Site.value (u : Site e d T v q i) :
    piece v q i = (d/T) • e := by
  rw [piece,u.zero,smul_zero,add_zero,u.radius,u.move,smul_smul,div_eq_inv_mul]

lemma Site.tangent (u : Site e d T v q i) (Y : Point) :
    e ⋆₃ diff v q i Y = -(e ⋆₃ edgeAt Y i)/T^2 := by
  simp only [diff,LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    smul_eq_mul,u.r,u.radius,u.zero,dot_add,dot_mul,dot_zero]
  simp only [impact_apply,u.project,u.move,dot_sub,dot_mul,u.unit]
  have h:=u.gap
  have k:=u.ahead
  field_simp
  ring

lemma projected (k : n ⋆₃ edgeAt v i=0) (q Y : Point) :
    n ⋆₃ diff v q i Y =
    OpenImpulse.factor v q i * (n ⋆₃ edgeAt Y i) + rateB v q i Y * (n ⋆₃ edgeAt q i) := by
  simp only [diff,LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    dot_add,dot_mul,impact_apply,dot_sub,k,mul_zero,sub_zero,zero_add]

lemma Site.normal (u : Site e d T v q i) (k : n ⋆₃ e=0) (Y : Point) :
    n ⋆₃ diff v q i Y = (n ⋆₃ edgeAt Y i)/(2*T^2) := by
  have j : n ⋆₃ edgeAt v i=0 := by rw [u.move,dot_mul,k,mul_zero]
  rw [projected j,u.factor,u.place,dot_mul,j]
  ring

end
end Three.RayPiece

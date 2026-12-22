import OpenTiltFactor

/-! Agreement of both derivatives at a nonradial edge. -/
namespace Three.OpenTilt
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


lemma piece_eq (p : Apart v) (e : Ahead v q) (i : Edge) :
    piece v q i = ExitImpulse.piece v q i := by
  by_cases a : liftSq v q i=0
  · have l := OpenHeights.squared p q i
    rw [a,mul_zero] at l
    have z : impact v i q = 0 := by_contra fun h => self_ne h l
    rw [piece,ExitImpulse.piece,beta,z,smul_zero,smul_zero,smul_zero]
  rw [piece,ExitImpulse.piece,tilt p e,beta,mul_smul,smul_inv_smul₀ a]

lemma diff_eq (p : Apart v) (e : Ahead v q) (a : liftSq v q i ≠ 0) (Y : Point) :
    diff v q i Y = ExitImpulse.diff v q i Y := by
  have b : impact v i q = liftSq v q i • beta v q i := by
    rw [beta,smul_inv_smul₀ a]
  have b₁ : rateR v q i Y = (size v q i)⁻¹ * (center v q i*center v Y i+radial v q i Y) := rfl
  rw [ExitImpulse.combine a,diff,LinearMap.add_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,b₁,b,←mul_smul,factor_rate p e,
    delta_apply,tilt p e,mul_smul (OpenImpulse.factor v q i) (liftSq v q i),smul_inv_smul₀ a]
  funext j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

end
end Three.OpenTilt

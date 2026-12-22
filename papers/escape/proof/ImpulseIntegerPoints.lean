import ImpulseBridgeFinal

/-! One rational free line with three integral initial distances and three distinct speeds. -/
namespace Three.ImpulseInteger
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge


def points : Point := pack ![0,0,4] ![-12,0,5]
def speeds : Point := pack ![3,0,0] ![-3,4,0]
def seed : State := (points,speeds)

theorem qx : edgeAt points .x = ![0,0,4] := ImpulseGeometry.left _ _
theorem qy : edgeAt points .y = ![-12,0,5] := ImpulseGeometry.right _ _
theorem qz : edgeAt points .z = ![-12,0,9] := by
  rw [at_z,qx,qy]; funext i; fin_cases i <;> norm_num
theorem vx : edgeAt speeds .x = ![3,0,0] := ImpulseGeometry.left _ _
theorem vy : edgeAt speeds .y = ![-3,4,0] := ImpulseGeometry.right _ _
theorem vz : edgeAt speeds .z = ![0,4,0] := by
  rw [at_z,vx,vy]; funext i; fin_cases i <;> norm_num

lemma dx : RealPhase.dist speeds .x = 3 := by
  rw [RealPhase.dist,vx,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by norm_num)]
  norm_num [dot3]

lemma dy : RealPhase.dist speeds .y = 5 := by
  rw [RealPhase.dist,vy,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by norm_num)]
  norm_num [dot3]

lemma dz : RealPhase.dist speeds .z = 4 := by
  rw [RealPhase.dist,vz,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by norm_num)]
  norm_num [dot3]

lemma independent : edgeAt speeds .x ×₃ edgeAt speeds .y ≠ 0 := by
  intro h
  have t := congrFun h 2
  norm_num [vx,vy,cross] at t

end
end Three.ImpulseInteger

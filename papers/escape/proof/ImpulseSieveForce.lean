import ImpulseSieveData

/-! The factor of the area vector in each velocity-space moment. -/
namespace Three.ImpulseSieve
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge
variable {q v : Point} {e f : Edge} {x y w n : V ℝ} {c : ℝ}

def invCube (v : Point) (e : Edge) := (RealPhase.dist v e)⁻¹ ^ 3

def torque (m : Data) (v : Point) : Edge → ℝ
  | .x => m.m₃ * (invCube v .y - invCube v .z)
  | .y => m.m₁ * (invCube v .z - invCube v .x)
  | .z => m.m₂ * (invCube v .x - invCube v .y)

lemma Pass.cube_ne (h : Pass q v) (hef : e≠f) : invCube v e ≠ invCube v f := by
  intro eq
  apply h.unequal e f hef
  have hh := inv_injective ((show Odd 3 by decide).pow_injective eq)
  change RealPhase.dist v e = RealPhase.dist v f at hh
  have u := congrArg (fun t => t^2) hh
  simpa only [speed,norm2,RealPhase.dist, Real.sq_sqrt (RealPhase.sq_nonneg _)] using u

lemma Pass.torque_ne (h : Pass q v) (m : Data) (e : Edge) : torque m v e ≠ 0 := by
  cases e
  · exact mul_ne_zero m.h₃.ne' (sub_ne_zero.mpr (h.cube_ne (show Edge.y≠.z by decide)))
  · exact mul_ne_zero m.h₁.ne' (sub_ne_zero.mpr (h.cube_ne (show Edge.z≠.x by decide)))
  · exact mul_ne_zero m.h₂.ne' (sub_ne_zero.mpr (h.cube_ne (show Edge.x≠.y by decide)))

lemma field_left (m : Data) (v : Point) :
    edgeAt (PathForce.A m v) .x =
    (-((m.m₁ + m.m₂) * invCube v .x)) • edgeAt v .x +
    (m.m₃ * invCube v .y) • edgeAt v .y +
    (-(m.m₃ * invCube v .z)) • edgeAt v .z := by
  funext i
  rw [at_x]
  simp only [PathForce.A,PathForce.coeff,Sum.elim_inl,Data.leftMass,PathForce.component,
    PathForce.axis,id_eq,invCube,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma field_right (m : Data) (v : Point) :
    edgeAt (PathForce.A m v) .y =
    (m.m₁ * invCube v .x) • edgeAt v .x +
    (-((m.m₂ + m.m₃) * invCube v .y)) • edgeAt v .y +
    (-(m.m₁ * invCube v .z)) • edgeAt v .z := by
  funext i
  rw [at_y]
  simp only [PathForce.A,PathForce.coeff,Sum.elim_inr,Data.rightMass,PathForce.component,
    PathForce.axis,id_eq,invCube,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma relative_torque (m : Data) (v : Point) (e : Edge) :
    edgeAt v e ×₃ edgeAt (PathForce.A m v) e = torque m v e • pole v := by
  have a := cross_flip (edgeAt v .y) (edgeAt v .x)
  cases e <;>
    simp only [torque, pole,at_z,field_left,field_right,cross_sum,cross_scaled,sum_cross,
      cross_self,a,smul_zero,zero_add,add_zero] <;>
    funext i <;> simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] <;> ring

end
end Three.ImpulseSieve

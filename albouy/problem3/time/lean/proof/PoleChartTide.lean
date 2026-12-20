import PoleChartRegular

/-! An auxiliary velocity whose cross product gives the required angular correction. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse
namespace Site
variable (p : Site)


def force (b : ℝ) (w : Space) := p.m.G*p.m.m₃ / len (p.leg b w)^3
def tide (w : Space) :=
  p.force (-p.α) w • p.leg (-p.α) w - p.force p.β w • p.leg p.β w
def torque (w : Space) := p.μ • (w.2.1 ×₃ p.tide w)
def twist (w : Space) :=
  p.μ*(p.force (-p.α) w-p.force p.β w)*(w.2.2.2 ⋆₃ w.2.1)
def lift (w : Space) :=
  (p.ν*p.N w.2)⁻¹ • p.n w.2 + p.twist w • w.2.2.2
def B (w : Space) : State := (0,p.tide w,p.lift w)

lemma leg_spin (b : ℝ) (w : Space) : w.2.1 ×₃ p.leg b w = w.2.1 ×₃ p.n w.2 := by
  rw [leg,cross_sum,cross_scaled,cross_self,smul_zero,add_zero]
lemma torque_eq (w : Space) :
    p.torque w = (p.μ*(p.force (-p.α) w-p.force p.β w)) • (w.2.1 ×₃ p.n w.2) := by
  rw [torque,tide,cross_diff,cross_scaled,cross_scaled,leg_spin,leg_spin,←sub_smul,smul_smul]
lemma twist_eq (w : Space) : p.torque w ×₃ w.2.2.2 = p.twist w • p.n w.2 := by
  have h : w.2.2.2 ⋆₃ p.n w.2 = 0 := by rw [n,dot_comm,cross_dot_r]
  rw [torque_eq,scaled_cross,cross_double,h,zero_smul,sub_zero,smul_smul]
  rfl

theorem rotate (w : Space) :
    p.C w.2 ×₃ p.lift w = p.tangent w.2 + p.torque w ×₃ w.2.2.2 := by
  rw [lift,cross_sum,cross_scaled,cross_scaled,twist_eq]
  rfl

lemma tide0 (z : State) : p.tide (0,z) = 0 := by simp [tide,force,leg0]
lemma lift0 (z : State) : p.lift (0,z) = (p.ν*p.N z)⁻¹ • p.n z := by
  simp [lift,twist,force,leg0]

end Site

end
end Three.PoleChart

import PoleJacobiPassage

/-! The proposed field gives the exact derivative of the scaled spectator position. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable {p : Site} {w : Space}

namespace Passage
variable (c : Passage p w)


def scale (p : Site) (w : Space) (t : ℝ) := w.1 + t * (-(w.1^2)*p.a w)
def trial (p : Site) (w : Space) (t : ℝ) := w.2.2.2 + t • (w.1^2 • p.lift w)
def axis (t : ℝ) := p.L - p.μ • (c.x t ×₃ c.v t)
def ray (t : ℝ) := scale p w t • c.y t

lemma zeroth : c.axis 0 = p.C w.2 := by rw [axis,c.x0,c.v0];rfl
lemma base : c.ray 0 = p.n w.2 := by
  simp only [ray,scale,c.y0,zero_mul,add_zero,Y,smul_inv_smul₀ c.legal.sign.ne']

lemma derivative_axis :
    HasDerivAt c.axis (-(w.1^2) • p.torque w) 0 := by
  have h := ((cross_rate c.dx c.dv).const_smul p.μ).const_sub p.L
  rw [c.v0,c.x0,cross_self,zero_add,accel,cross_sum,cross_scaled,cross_self,
    smul_zero,zero_add,cross_scaled,smul_comm,←neg_smul] at h
  exact h

lemma rate_scale (p : Site) (w : Space) : HasDerivAt (scale p w) (-(w.1^2)*p.a w) 0 :=
  affine w.1 _

lemma derivative_ray :
    HasDerivAt c.ray (w.1^2 • p.tangent w.2) 0 := by
  have h := (rate_scale p w).smul c.dy
  rw [c.y0] at h
  convert! h using 1
  funext i
  simp only [Vout,scale,Y,zero_mul,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have b := c.legal.sign.ne'
  field_simp
  ring

lemma ray_turn : HasDerivAt c.ray
    (((-(w.1^2)) • p.torque w) ×₃ trial p w 0 + c.axis 0 ×₃ (w.1^2 • p.lift w)) 0 := by
  rw [c.zeroth,trial,zero_smul,add_zero,scaled_cross,cross_scaled,p.rotate,smul_add,neg_smul]
  rw [add_comm (w.1^2 • p.tangent w.2),←add_assoc,neg_add_cancel,zero_add]
  exact c.derivative_ray

end Passage

end
end Three.PoleChart.Site

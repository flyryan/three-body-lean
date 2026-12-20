import PoleEllipseRadius

/-! Radial acceleration and angular momentum identities before the time change. -/
namespace Three.PoleEllipse
noncomputable section
open Filter Topology
namespace Seed
variable (p : Seed)
open Real


lemma anchored (i : Fin 3) : p.a*p.C i = p.c*p.A i+p.b*p.B i := by
  have h := congrFun p.offset i
  simpa only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] using h

lemma radial_law (t : ℝ) :
    p.R t • p.D t - p.dR t • p.U t = (-p.a) • p.X t := by
  funext i
  simp only [R,D,dR,U,X,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  linear_combination p.anchored i - (p.c*p.A i+p.b*p.B i)*sin_sq_add_cos_sq t

lemma wedge (t : ℝ) (a b : V ℝ) :
    (cos t • a + sin t • b) ×₃ ((-sin t) • a + cos t • b) = a ×₃ b := by
  simp only [sum_cross,cross_sum,scaled_cross,cross_scaled,cross_self,smul_zero,zero_add,
    add_zero, cross_flip b a]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
  linear_combination (a ×₃ b) i * sin_sq_add_cos_sq t

lemma turn (t : ℝ) : p.a • (p.C ×₃ p.U t) = (p.R t-p.a) • (p.A ×₃ p.B) := by
  rw [← scaled_cross,p.offset,U]
  simp only [sum_cross,cross_sum,scaled_cross,cross_scaled,cross_self,smul_zero,zero_add,
    add_zero, cross_flip p.B p.A]
  funext i
  simp only [R,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
  ring

theorem momentum (t : ℝ) : p.X t ×₃ p.U t = p.R t • (p.x ×₃ p.u) := by
  rw [X,sum_cross,show (cos t • p.A + sin t • p.B) ×₃ p.U t = p.A ×₃ p.B from
    wedge t p.A p.B,p.AB]
  have z := p.turn t
  rw [p.AB] at z
  funext i
  have e := congrFun z i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] at e ⊢
  apply mul_left_cancel₀ p.major.ne'
  linear_combination e

end Seed

end
end Three.PoleEllipse

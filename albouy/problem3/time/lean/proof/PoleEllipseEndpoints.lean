import PoleEllipseShape

/-! Initial data recur with a strictly positive time gain and exact conservation. -/
namespace Three.PoleEllipse
noncomputable section
open Filter Topology
namespace Seed
variable (p : Seed)
open Real


lemma init (t : ℝ) (s : sin t = 0) (v : cos t = 1) (w : ℝ) :
    p.X t = p.x ∧ p.speed w t = w • p.u ∧ p.date w t = p.a*t/w := by
  have hr := p.dist.ne'
  refine ⟨by simp [X,s,v,C],?_,by simp [date,s,v]⟩
  have hr' : p.R t = p.r := by simp [R,s,v,c]
  simp only [speed,hr',U,s,neg_zero,zero_smul,v,one_mul,zero_add,B,smul_smul]
  rw [div_mul_cancel₀ w hr]

theorem start (w : ℝ) :
    p.X 0 = p.x ∧ p.speed w 0 = w • p.u ∧ p.date w 0 = 0 := by
  simpa using p.init 0 sin_zero cos_zero w

theorem finish {w : ℝ} (hw : 0 < w) :
    p.X (2*π) = p.x ∧ p.speed w (2*π) = w • p.u ∧ p.date w (2*π) ≠ p.date w 0 := by
  obtain ⟨x,v,t⟩ := p.init (2*π) sin_two_pi cos_two_pi w
  refine ⟨x,v,?_⟩
  rw [t,(p.start w).2.2]
  exact (div_pos (mul_pos p.major (mul_pos (by norm_num) pi_pos)) hw).ne'

lemma spin_kept (w t : ℝ) : p.X t ×₃ p.speed w t = p.x ×₃ (w • p.u) := by
  rw [speed,cross_scaled,p.momentum,smul_smul,div_mul_cancel₀ _ (p.positive t).ne',cross_scaled]

theorem energy_kept (w t : ℝ) :
    specific (w^2*p.a) (p.X t) (p.speed w t) = -(w^2)/2 := by
  have h := (p.positive t).ne'
  rw [specific,p.radius,speed,mul_dot,dot_mul,p.tangent]
  field_simp
  ring

end Seed

end
end Three.PoleEllipse

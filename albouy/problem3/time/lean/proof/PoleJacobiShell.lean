import PoleJacobiLeg

/-! The outgoing branch has precisely the requested energy and angular vector. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable {p : Site} {w : Space}


def phase (p : Site) (w : Space) : RealPhase.State :=
  (p.pair w.2.1 (p.Y w),p.pair w.2.2.1 (p.Vout w))
def hit (p : Site) (w : Space) : RealPhase.Snapshot :=
  (p.triple w.2.1 (p.Y w),p.triple w.2.2.1 (p.Vout w))

lemma relative (p : Site) (w : Space) : RealPhase.relative (p.hit w) = p.phase w :=
  Prod.ext (p.read _ _) (p.read _ _)

lemma Legal.dot (d : p.Legal w) : 0 < p.n w.2 ⋆₃ p.Vout w := by
  rw [Vout,dot_add,dot_mul,dot_mul,perpendicular,mul_zero,add_zero]
  exact mul_pos d.coeff (N_pos d.base)

lemma Legal.saved (d : p.Legal w) :
    p.ν • ((p.Y w) ×₃ (p.Vout w)) = p.C w.2 := by
  have h : p.n w.2 ⋆₃ p.C w.2 = 0 := by rw [n,cross_dot_l]
  rw [Y,Vout,scaled_cross,cross_sum,cross_scaled,cross_self,smul_zero,zero_add,
    cross_scaled,smul_smul (w.1⁻¹) w.1,inv_mul_cancel₀ d.sign.ne',one_smul,tangent,cross_scaled,
    double_cross,h,zero_smul,sub_zero]
  change p.ν • ((p.ν*p.N w.2)⁻¹ • (p.N w.2 • p.C w.2)) = _
  rw [smul_smul,smul_smul,mul_right_comm,
    mul_inv_cancel₀ (mul_pos p.ν_pos (N_pos d.base)).ne',one_smul]

lemma Legal.magnitude (d : p.Legal w) :
    p.ν * (p.Vout w ⋆₃ p.Vout w) = 2*(p.h-p.e w.2+w.1*p.U w) := by
  have g : p.a w^2 = p.speedSq w := Real.sq_sqrt d.good.root.le
  have t : p.Vout w ⋆₃ p.Vout w =
      p.a w^2*p.N w.2+w.1^2*(p.tangent w.2 ⋆₃ p.tangent w.2) := by
    simp only [Vout,dot_add,add_dot,dot_mul,mul_dot,dot_comm (p.tangent w.2) (p.n w.2),perpendicular,N]
    ring
  rw [t,g,speedSq,div_mul_cancel₀ _ (N_pos d.base).ne',sub_add_cancel,
    mul_div_cancel₀ _ p.ν_pos.ne']

theorem Legal.enter (d : p.Legal w) : p.hit w ∈ p.m.shell p.h p.L := by
  refine ⟨⟨d.apart,p.center _ _,p.center _ _⟩,?_,?_⟩
  · simp only [hit,total,d.sum,d.magnitude]
    ring
  · simp only [hit,angular,d.saved,C,biv,add_sub_cancel]

theorem Legal.regular (d : p.Legal w) : RealPhase.regular (p.phase w) := by
  rw [←relative]
  exact (p.hit w).1.admissible.mpr d.apart

end
end Three.PoleChart.Site

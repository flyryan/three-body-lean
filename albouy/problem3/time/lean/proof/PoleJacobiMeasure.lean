import PoleJacobiCenter

/-! Kinetic, angular and energy identities in ordinary space. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable (p : Site)


theorem kinetic (v u : V ℝ) :
    p.m.kinetic (p.triple v u) = p.μ*(v ⋆₃ v)/2 + p.ν*(u ⋆₃ u)/2 := by
  simp only [RealPhase.Data.kinetic,triple,add_dot,dot_add,sub_dot,dot_sub,mul_dot,dot_mul,
    dot_comm v u]
  linear_combination (v ⋆₃ v)/2*p.eff + (u ⋆₃ u)/2*p.exterior + p.δ*(u ⋆₃ v)*p.weights

lemma diff_cross (x y z : V ℝ) : (x-y) ×₃ z = x ×₃ z - y ×₃ z := by
  rw [cross_flip,cross_diff,cross_flip z x,cross_flip z y]
  abel

theorem angular (x y v u : V ℝ) :
    p.m.angular (p.triple x y) (p.triple v u) = p.μ • (x ×₃ v) + p.ν • (y ×₃ u) := by
  funext i
  simp only [RealPhase.Data.angular,triple,sum_cross,cross_sum,diff_cross,cross_diff,
    scaled_cross,cross_scaled,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  linear_combination (x ×₃ v) i*p.eff + (y ×₃ u) i*p.exterior +
    p.δ*((x ×₃ u) i+(y ×₃ v) i)*p.weights

lemma binary : p.μ*p.κ = p.m.G*p.m.m₁*p.m.m₂ := by
  have h := p.M_pos.ne'
  unfold μ κ
  field_simp

def amounts (x y v u : V ℝ) :=
  p.μ*specific p.κ x v + p.ν*(u ⋆₃ u)/2 -
    (p.m.G*p.m.m₂*p.m.m₃/len (y-p.α • x) + p.m.G*p.m.m₁*p.m.m₃/len (y+p.β • x))

theorem total (x y v u : V ℝ) :
    p.m.energy (p.triple x y) (p.triple v u) = p.amounts x y v u := by
  rw [RealPhase.Data.energy,p.kinetic,RealPhase.Data.potential,p.first,p.second,p.third]
  unfold amounts specific
  rw [←p.binary]
  change _ - (p.μ*p.κ/len x + p.m.G*p.m.m₂*p.m.m₃/len (y-p.α • x) +
    p.m.G*p.m.m₁*p.m.m₃/len (y+p.β • x)) = _
  ring

end
end Three.PoleChart.Site

import PoleJacobiPair

/-! Reduced masses and the center-of-mass frame. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable (p : Site)


theorem weights : p.m.m₁*p.β = p.m.m₂*p.α := by unfold α β; ring
theorem balance : p.m.m₃*p.ξ = p.M*p.δ := by unfold δ ξ; ring

variable (x y : V ℝ)
theorem center : p.m.Centered (p.triple x y) := by
  funext i
  simp only [triple, Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,smul_eq_mul]
  have b := p.balance
  unfold M at b
  linear_combination -(x i)*p.weights + y i*b

theorem read : (p.triple x y).pair = p.pair x y := by
  rw [RealPhase.Triple.pair,p.first,p.second,pair]
theorem combine : p.m.body (p.pair x y) = p.triple x y := by
  rw [←p.read]
  exact p.m.centered_body (p.center _ _)

lemma eff : p.m.m₁*p.β^2 + p.m.m₂*p.α^2 = p.μ := by
  have h := p.M_pos.ne'
  unfold α β μ
  field_simp
  unfold M
  ring

lemma exterior :
    (p.m.m₁+p.m.m₂)*p.δ^2 + p.m.m₃*p.ξ^2 = p.ν := by
  change p.M*p.δ^2 + p.m.m₃*p.ξ^2 = p.ν
  have h := p.m.mass_pos.ne'
  unfold δ ξ ν
  change p.M*(p.m.m₃/p.m.mass)^2 + p.m.m₃*(p.M/p.m.mass)^2 = p.M*p.m.m₃/p.m.mass
  field_simp
  unfold RealPhase.Data.mass M
  ring

end
end Three.PoleChart.Site

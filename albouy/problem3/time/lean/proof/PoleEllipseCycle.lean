import PoleEllipseChoose
import PoleEllipseEquations

/-! Every negative-energy, nonradial Kepler trajectory supplies an analytic cycle. -/
namespace Three.PoleEllipse
noncomputable section
open Filter Topology


abbrev State := V ℝ × V ℝ × V ℝ

def energy (κ : ℝ) (z : State) := specific κ z.1 z.2.1
def biv (z : State) := z.1 ×₃ z.2.1

def K (κ : ℝ) (z : State) : State :=
  (z.2.1, (-κ / len z.1^3) • z.1, 0)

structure Same (κ : ℝ) (s z : State) : Prop where
  energy : energy κ z = energy κ s
  angle : biv z = biv s
  extra : z.2.2 = s.2.2

theorem cycle {κ : ℝ} {O : Set State} (s : State) (g : 0 < κ)
    (j : biv s ≠ 0) (e : energy κ s < 0)
    (inside : ∀ z : State, Same κ s z → z ∈ O) :
    ∃ c : PoleClock.Cycle O (K κ) s, ∀ t, Same κ s (c.point t) := by
  obtain ⟨p,w,hw,x,v,u⟩ := choose g j e
  let z : ℝ → State := fun t => (p.X t,p.speed w t,s.2.2)
  have first : z 0 = s := by
    simp only [z,(p.start w).1,(p.start w).2.1,x,v]
  have last : z (2*Real.pi) = s := by
    simp only [z,(p.finish hw).1,(p.finish hw).2.1,x,v]
  have con (t : ℝ) : Same κ s (z t) := by
    refine ⟨?_,?_,rfl⟩
    · have h (y : ℝ) : energy κ (z y) = -(w^2)/2 := by
        rw [← u]
        exact p.energy_kept w y
      exact (h t).trans ((h 0).symm.trans (congrArg (energy κ) first))
    · exact (p.spin_kept w t).trans (by rw [x,v];rfl)
  have path : AnalyticOnNhd ℝ z Set.univ := fun t _ =>
    (p.analytic_X t).prod ((p.analytic_speed w t).prod analyticAt_const)
  have run (t : ℝ) : HasDerivAt z (deriv (p.date w) t • K κ (z t)) t := by
    have h := (p.physical_X hw t).prodMk
      ((p.physical_speed w t).prodMk (hasDerivAt_const t s.2.2))
    rw [u] at h
    simpa only [K,z,Prod.smul_mk,smul_zero] using h
  exact ⟨⟨z,p.date w,2*Real.pi,first,last,(p.finish hw).2.2,
    fun t => inside _ (con t),path,fun t _ => p.analytic_date hw t,run⟩,con⟩

end
end Three.PoleEllipse

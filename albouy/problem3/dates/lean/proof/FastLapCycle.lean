import FastSlideFinal
import PoleFlatFinal

/-! A complete traversal with its exact duration in the physical clock. -/
namespace Three.FastLap
noncomputable section
open Filter Topology Set PoleClock PoleEllipse PoleChart FastTurn

theorem cycle {κ : ℝ} {O : Set State} (s : State) (g : 0 < κ)
    (j : biv s ≠ 0) (e : energy κ s < 0)
    (inside : ∀ z : State, Same κ s z → z ∈ O) :
    ∃ (w : ℝ) (c : Lap O (K κ) s), 0 < w ∧ energy κ s = -(w^2)/2 ∧
      c.date c.period - c.date 0 = 2*Real.pi*κ/w^3 ∧ ∀ t, Same κ s (c.point t) := by
  obtain ⟨p,w,hw,x,v,u⟩ := PoleEllipse.choose g j e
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
  have mono : StrictMono (p.date w) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(p.derivative_date w t).deriv]
    exact div_pos (p.positive t) hw
  refine ⟨w,⟨⟨z,p.date w,2*Real.pi,first,last,(p.finish hw).2.2,
    fun t => inside _ (con t),path,fun t _ => p.analytic_date hw t,run⟩,
    by positivity,fun _ k => ⟨mono.monotone k.1,mono.monotone k.2⟩⟩,hw,?_,?_,con⟩
  · change specific κ s.1 s.2.1 = _
    simpa only [u,(p.start w).1,(p.start w).2.1,x,v] using p.energy_kept w 0
  · change p.date w (2*Real.pi) - p.date w 0 = _
    rw [(p.start w).2.2,(p.init _ Real.sin_two_pi Real.cos_two_pi w).2.2,← u]
    field_simp
    ring

end
end Three.FastLap

import PoleJacobiReturn

/-! The physical flow differentiates every phase observable along the chart. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable {p : Site} {w : Space}

namespace Passage
variable (c : Passage p w)


lemma outbound : ∀ᶠ t in 𝓝 (0:ℝ), 0 < c.ray t ⋆₃ c.u t := by
  have h := dot_rate c.derivative_ray (p.y_deriv (c.run.second c.zero))
  have a : HasDerivAt (fun t => c.ray t ⋆₃ c.u t) _ 0 := h
  have b : 0 < c.ray 0 ⋆₃ c.u 0 := by rw [c.base,c.u0];exact c.legal.dot
  exact a.continuousAt.eventually (lt_mem_nhds b)

/-- The positive radial branch agrees with the Newton trajectory locally.
    This is an identity along a curve, not just equality of first-order data. -/
theorem recovers : p.phase ∘ c.path =ᶠ[𝓝 (0:ℝ)] c.q := by
  filter_upwards [c.good,c.kept,c.outbound] with t a b h
  have s := c.exact_ray t a b
  have y : p.Y (c.path t) = c.y t := by
    rw [Y,s,ray]
    exact inv_smul_smul₀ a.sign.ne' _
  have v : c.u t = p.Vout (c.path t) := by
    apply a.unique
    · rw [y]
      exact b
    · rw [s];exact h
  rw [Function.comp_apply,phase,y,←v]
  exact Prod.ext (p.repack _) (p.repack _)

theorem measure (f : RealPhase.Phase) :
    HasDerivAt (fun t => RealPhase.observe (p.phase (c.path t)) f)
      (RealPhase.observe (p.phase w) (p.m.derivative f)) 0 := by
  have a := c.run.chain c.zero f
  rw [c.start] at a
  exact a.congr_of_eventuallyEq (c.recovers.mono fun _ e => congrArg (fun u => RealPhase.observe u f) e)

end Passage

end
end Three.PoleChart.Site

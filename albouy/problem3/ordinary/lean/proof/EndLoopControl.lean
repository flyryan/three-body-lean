import EndLoopSigns

/-! The reference path is constant through each nearby coupling. -/
namespace Three.EndLoop
noncomputable section
open RealPhase PathForce TailChart LaunchChart MassForm FreeTangent FreeImpulse EndGenerator EndJump ImpulseBridge Filter Topology
variable {m : Data} {σ s k : ℝ} {x y z : State}


variable (R : Route m x s)

def onWay (R : Route m x s) (k : ℝ) := out R (k,x)
def anchor (R : Route m x s) (k : ℝ) : Args := (k,0,onWay R k)
def initial (R : Route m x s) (k : ℝ) : Bundle := (k,onWay R k)

theorem onWay_at : AnalyticAt ℝ (onWay R) 0 := by
  have j : AnalyticAt ℝ (fun k : ℝ => ((k,x) : Bundle)) 0 :=
    analyticAt_id.prod analyticAt_const
  exact (out_at R).comp_of_eq j rfl

theorem onWay_zero : onWay R 0=shiftBy m s x := out_zero R

theorem anchor_at : AnalyticAt ℝ (anchor R) 0 :=
  analyticAt_id.prod (analyticAt_const.prod (onWay_at R))

theorem anchor_zero : anchor R 0=(0,0,shiftBy m s x) := by simp only [anchor,onWay_zero]

theorem anchor_limit : Tendsto (anchor R) (𝓝 0) (𝓝 (0,0,shiftBy m s x)) := by
  simpa only [anchor_zero] using (anchor_at R).continuousAt.tendsto

theorem initial_limit : Tendsto (initial R) (𝓝 0) (𝓝 (0,shiftBy m s x)) := by
  have j : Tendsto (fun k : ℝ => ((k,x) : Bundle)) (𝓝 0) (𝓝 (0,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (out_limit R).comp j

theorem fixed : ∀ᶠ k in 𝓝 (0:ℝ),
    HasDerivAt (fun b => control R (k,b,x)) 0 0 := by
  have t : Tendsto (fun k : ℝ => ((k,0,x) : Args)) (𝓝 0) (𝓝 (0,0,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t.eventually (reference R).eventually_nhds] with k u
  have e : Tendsto (fun b : ℝ => ((k,b,x) : Args)) (𝓝 0) (𝓝 (k,0,x)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  exact (hasDerivAt_const (0:ℝ) x).congr_of_eventuallyEq (e.eventually u)

end
end Three.EndLoop

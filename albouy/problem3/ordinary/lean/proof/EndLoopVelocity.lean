import EndLoopControl

/-! Compute the variation of the return using a second path with known zero velocity. -/
namespace Three.EndLoop
noncomputable section
open RealPhase PathForce TailChart LaunchChart MassForm FreeTangent FreeImpulse EndGenerator EndJump ImpulseBridge Filter Topology
variable {m : Data} {σ s k : ℝ} {x y z : State}


variable (R : Route m x s)

def returned (R : Route m x s) (k : ℝ) : State :=
  fderiv ℝ (back R) (anchor R k)
    (0,0,EndGenerator.difference R.plus R.minus (initial R k))

theorem middle_deriv (P : Portal m σ (shiftBy m s x)) :
    ∀ᶠ k in 𝓝 (0:ℝ), HasDerivAt (fun b => middle R P (k,b,x))
      (0,1,EndGenerator.slope P (initial R k)) 0 ∧
      middle R P (k,0,x)=anchor R k := by
  have a : Tendsto (fun k : ℝ => ((k,x) : Bundle)) (𝓝 0) (𝓝 (0,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [(initial_limit R).eventually (slide_slope P), a.eventually (middle_base R P)]
    with k d b
  exact ⟨(hasDerivAt_const (0:ℝ) k).prodMk ((hasDerivAt_id' 0).prodMk d),b⟩

theorem return_deriv (P : Portal m σ (shiftBy m s x)) :
    ∀ᶠ k in 𝓝 (0:ℝ), HasDerivAt (fun b => back R (middle R P (k,b,x)))
      (fderiv ℝ (back R) (anchor R k) (0,1,EndGenerator.slope P (initial R k))) 0 := by
  filter_upwards [middle_deriv R P,(anchor_limit R).eventually
    (back_at R).eventually_analyticAt] with k d g
  have e := g.differentiableAt.hasFDerivAt
  rw [←d.2] at e
  have u := e.comp_hasDerivAt (f:=fun b => middle R P (k,b,x)) 0 d.1
  rw [d.2] at u
  exact u

theorem loop_rate :
    ∀ᶠ k in 𝓝 (0:ℝ), HasDerivAt (fun b => loop R (k,b,x)) (returned R k) 0 := by
  filter_upwards [return_deriv R R.minus,return_deriv R R.plus,fixed R] with k a b g
  have t := b.unique g
  have e : returned R k =
      fderiv ℝ (back R) (anchor R k) (0,1,EndGenerator.slope R.minus (initial R k)) := by
    have h := congrArg (fun c : State =>
      fderiv ℝ (back R) (anchor R k) (0,1,EndGenerator.slope R.minus (initial R k))-c) t
    rw [←map_sub,sub_zero] at h
    simpa only [returned,EndGenerator.difference,Prod.mk_sub_mk,sub_self] using h
  rw [e]
  exact a

end
end Three.EndLoop

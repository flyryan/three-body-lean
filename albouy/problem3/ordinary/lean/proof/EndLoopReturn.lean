import EndLoopVelocity

/-! At zero coupling the last leg transports the limiting vector by the opposite free shift. -/
namespace Three.EndLoop
noncomputable section
open RealPhase PathForce TailChart LaunchChart MassForm FreeTangent FreeImpulse EndGenerator EndJump ImpulseBridge Filter Topology
variable {m : Data} {σ s k : ℝ} {x y z : State}


variable (R : Route m x s)

theorem back_action (w : State) :
    fderiv ℝ (back R) (0,0,shiftBy m s x) (0,0,w) = kick m x.2 (-s) w := by
  let y := shiftBy m s x
  let a : ℝ → State := fun t => y+t • w
  let b : ℝ → Args := fun t => (0,0,a t)
  have h : a 0=y := by simp [a]
  have j : b 0=(0,0,y) := by simp [b,h]
  have d : HasDerivAt a w 0 := travel y w
  have u : HasDerivAt b (0,0,w) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk d)
  have e : HasFDerivAt (back R) (fderiv ℝ (back R) (0,0,y)) (b 0) := by
    rw [j]
    exact (back_at R).differentiableAt.hasFDerivAt
  have l := e.comp_hasDerivAt 0 u
  have n : Apart (a 0).2 := by rw [h]; exact R.free.1
  have v := shift_rate m d n (-s)
  rw [h] at v
  have c : Tendsto a (𝓝 0) (𝓝 y) := h ▸ d.continuousAt
  have t : (fun r => back R (b r)) =ᶠ[𝓝 0] (fun r => shiftBy m (-s) (a r)) := by
    filter_upwards [c.eventually (jump_germ R.plus R.start (-s))] with r hr
    simp only [back,backArg,b,sub_zero]
    exact hr
  exact l.unique (v.congr_of_eventuallyEq t)

theorem initial_difference :
    HasDerivAt (fun k => EndGenerator.difference R.plus R.minus (initial R k))
      (FreeImpulse.bracket m (shiftBy m s x)) 0 :=
  EndGenerator.difference_rate R.plus R.minus R.free (onWay_zero R)
    (onWay_at R).differentiableAt.hasDerivAt

def direction (R : Route m x s) (k : ℝ) : Args :=
  (0,0,EndGenerator.difference R.plus R.minus (initial R k))

theorem direction_zero : direction R 0=0 := by
  simp only [direction,initial,onWay_zero,difference_zero]
  rfl

theorem direction_rate :
    HasDerivAt (direction R) (0,0,FreeImpulse.bracket m (shiftBy m s x)) 0 :=
  (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
    (initial_difference R))

end
end Three.EndLoop

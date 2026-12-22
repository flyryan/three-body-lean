import ExitBearingIdentity

/-! A planar tail forces both asymptotic vectors into that plane. -/
namespace Three.ExitBearing
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve RealPhase.Data RealPhase.Data.Frame ExitMirror
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track}


theorem recover (p : Sol m g v b H)
    (a : ∀ᶠ t in atTop,ExitMirror.turn n (pos m g v b H t)=pos m g v b H t) :
    ExitMirror.turn n v = v ∧ ExitMirror.turn n b=b := by
  have c : Continuous (ExitMirror.turn n) := (ExitMirror.turn n).continuous_of_finiteDimensional
  have u : ExitMirror.turn n v=v := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (c.continuousAt.tendsto.comp (TailFlight.ratio p)) (TailFlight.ratio p)
    filter_upwards [a] with t e
    simp only [Function.comp_apply,map_smul,e]
  have j := (late (R m v H) (R_zero m _ p.at_zero)).const_smul (2*g)
  rw [smul_zero] at j
  have d := j.const_add b
  rw [add_zero] at d
  refine ⟨u, tendsto_nhds_unique_of_eventuallyEq (c.continuousAt.tendsto.comp d) d ?_⟩
  filter_upwards [a] with t e
  simp only [TailFlight.pos,map_add,map_smul,ExitMirror.force,u] at e
  simp only [Function.comp_apply,map_add,map_smul]
  rw [add_right_comm _ _ ((2*g) • ExitMirror.turn n (TailFlight.tail (R m v H) t)),
    add_right_comm ((t+4) • v + b) _ ((2*g) • TailFlight.tail (R m v H) t)] at e
  simpa only [add_assoc,add_left_cancel_iff] using add_right_cancel e

theorem criterion (p : Sol m g v b H) :
    (∀ᶠ t in atTop,ExitMirror.turn n (pos m g v b H t)=pos m g v b H t ∧
      ExitMirror.turn n (TailFlight.vel m g v H t)=TailFlight.vel m g v H t) ↔
      ExitMirror.turn n v=v ∧ ExitMirror.turn n b=b :=
  ⟨fun h=>recover p (h.mono fun _ z=>z.1),fun h=>fixed p h.1 h.2⟩

end
end Three.ExitBearing

import FlightSpinTorque

/-! The velocity correction multiplied by the large clock has a vector limit. -/
namespace Three.FlightSpin
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} 

lemma moment (f : Track) (e : view f 0 = 0) :
    Tendsto (fun t => (t+4) • M f (clock t)) atTop (𝓝 0) := by
  have w : Tendsto (P f) (𝓝 0) (𝓝 0) := by
    have h := (P_rate f 0).continuousAt.tendsto
    have z : P f 0=0 := funext fun i=>area_zero (f i)
    rw [←z]
    exact h
  have h := (w.comp clock_limit).sub (ExitBearing.late f e)
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun t => by
    simp only [Function.comp_apply,TailFlight.tail,sub_sub_cancel])

lemma correction (p : Sol m g v b H) :
    Tendsto (fun t => (t+4) • (TailFlight.vel m g v H t - v))
      atTop (𝓝 (-(g • A m v))) := by
  have h := (moment (R m v H) (R_zero m v p.at_zero)).const_smul (2*g)
  rw [smul_zero] at h
  have a := h.const_sub (-(g • A m v))
  rw [sub_zero] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop (-3:ℝ)] with t e
  have h₀ : (t+4)*(g*clock t^2)=g := by
    rw [mul_left_comm,clock_eq e,mul_one]
  rw [TailFlight.vel,smul_sub,smul_sub,smul_sub,smul_smul _ _ (A m v),h₀,
      smul_comm (2*g) (t+4)]
  abel
end
end Three.FlightSpin

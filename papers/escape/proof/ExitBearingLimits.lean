import ExitMirrorFinal

/-! The integral error in the position formula vanishes at infinity. -/
namespace Three.ExitBearing
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve RealPhase.Data RealPhase.Data.Frame ExitMirror
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track}


lemma late (f : Track) (e : view f 0=0) :
    Tendsto (TailFlight.tail f) atTop (𝓝 0) := by
  have w : Tendsto (P f) (𝓝 0) (𝓝 0) := by
    have h := (P_rate f 0).continuousAt.tendsto
    have z : P f 0=0 := funext fun i=>area_zero (f i)
    rw [← z]
    exact h
  have y : Tendsto (fun t=>M (shrink f (spot t)) 1) atTop (𝓝 0) := by
    have d := (shrink_limit f e).comp spot_limit
    apply tendsto_pi_nhds.mpr
    intro i
    have a : Tendsto (fun t=>shrink f (spot t) i) atTop (𝓝 (0:Seg)) :=
      (tendsto_pi_nhds.mp d i)
    have b := (evalM 1).continuous.continuousAt.tendsto.comp a
    simpa only [map_zero,evalM_eq,M,Function.comp_def,Pi.zero_apply] using! b
  have h := (w.comp clock_limit).sub (clock_limit.smul y)
  rw [smul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (-3:ℝ)] with T d
  have a := M_zoom f (spot T)
  rw [spot_value d] at a
  simp only [TailFlight.tail,Function.comp_apply,a,smul_smul]
  rw [show (T+4)*clock T^3=clock T by
    rw [show (T+4)*clock T^3=(T+4)*clock T^2*clock T by ring,clock_eq d,one_mul]]

end
end Three.ExitBearing

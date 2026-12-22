import FlightSpinVelocity

/-! Angular momentum at infinity comes from the intercept alone. -/
namespace Three.FlightSpin
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} 

lemma leading (p : Sol m g v b H) :
    Tendsto (fun t => Jm m (pos m g v b H t) v) atTop (𝓝 (Jm m b v)) := by
  have h := (ExitBearing.late (R m v H) (R_zero m v p.at_zero)).const_smul (2*g)
  rw [smul_zero] at h
  have a := h.const_add b
  rw [add_zero] at a
  have l := (cont m).continuousAt.tendsto.comp (a.prodMk_nhds
    (tendsto_const_nhds (x:=v)))
  refine l.congr' ?_
  filter_upwards with t
  change Jm m (b+(2*g) • TailFlight.tail (R m v H) t) v = _
  rw [TailFlight.pos,add_comm ((t+4) • v) b]
  simp only [Jm,Closure.left,show Closure.angular m v v=0 from same m v,
    show Closure.angular m (A m v) v=0 from reverse m v,smul_zero,add_zero]

theorem limit (p : Sol m g v b H) :
    Tendsto (fun t => Jm m (pos m g v b H t) (TailFlight.vel m g v H t))
      atTop (𝓝 (Jm m b v)) := by
  have a := (cont m).continuousAt.tendsto.comp ((TailFlight.ratio p).prodMk_nhds
    (correction p))
  have z : Jm m v (-(g • A m v))=0 := by
    rw [←neg_smul,scale,force,smul_zero]
  change Tendsto _ atTop (𝓝 (Jm m v (-(g • A m v)))) at a
  rw [z] at a
  have c := (leading p).add a
  rw [add_zero] at c
  refine c.congr' ?_
  filter_upwards [eventually_gt_atTop (-3:ℝ)] with t w
  let q := pos m g v b H t
  let y := TailFlight.vel m g v H t
  have ne : t+4≠0 := by linarith
  change Jm m q v + Jm m ((t+4)⁻¹ • q) ((t+4) • (y-v))=Jm m q y
  have ls : Jm m ((t+4)⁻¹ • q) (y-v)=(t+4)⁻¹ • Jm m q (y-v) :=
    Closure.left_scale _ _ _ _
  rw [scale,ls,smul_inv_smul₀ ne]
  simpa only [one_smul,show v+(y-v)=y by abel] using (right m q v (y-v) 1).symm
end
end Three.FlightSpin

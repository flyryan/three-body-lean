import OpenPlanesFinal

/-! A launch satisfying the original ideal carries every equation throughout its ordinary continuation. -/
namespace Three.OpenTransfer
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal ExitNormal ExitFamily
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple} {x w : Point} {Q Z : ℝ → Point} {h : Params → Track} {δ : ℝ}


theorem tail (sc : Scales m g d 1) (p : Sol m g v b H)
    (i : Trace.ideal m r ≤ RingHom.ker (RealPhase.observe (run m g v b H 1 d 1 0)))
    {P : Phase} (hp : P∈Trace.ideal m r) : ExitClock.holds m g v b H d P := by
  have c := TailFlight.ordinary p sc (one_pow 2)
  have a : (0:ℝ) ∈ times 1 d 1 := by norm_num [times]
  have h := Trace.valid c.lift _ (Trace.holds a)
  have b₀ : (m.body (run m g v b H 1 d 1 0).1, m.body (run m g v b H 1 d 1 0).2) ∈
      Trace.hull m r := ⟨h,by simpa only [relative,body_pair,Prod.mk.eta] using i⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t u
  have f : TailFlight.factor 1 d 1 * (d*t)=t := by
    have k := sc.distance.ne'
    rw [TailFlight.factor]
    field_simp
  have j : d*t ∈ times 1 d 1 := by
    change -3 < TailFlight.factor 1 d 1 * (d*t)
    rw [f]
    linarith
  have y := Trace.persistent m r c.lift a j b₀
  have k := RingHom.mem_ker.mp (y.2 hp)
  simpa only [relative,body_pair,run,f,one_mul,one_smul] using k

end
end Three.OpenTransfer

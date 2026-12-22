import OpenBarrierHull

/-! A launch in the indicated physical units forces a terminal equality. -/
namespace Three.OpenBarrier
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple}


theorem Thin.launch (h : Thin m r E ℓ n) (sc : Scales m g d 1)
    (f : Sol m g v b H) (w : Window v)
    (k : SampleMode.chosen (Trace.ideal m r) n
      (run m g v b H 1 d 1 0).1 (run m g v b H 1 d 1 0).2) :
    balance v = 0 := by
  have y : (1:ℝ)^2 = 1 := one_pow _
  have u : ∀ᶠ t in atTop,t ∈ times 1 d 1 := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t a
    simpa only [one_mul] using sc.ray y t a
  exact h.force (TailFlight.ordinary f sc y) (by norm_num [times]) u (ExitWitness.limit f sc) w k

end
end Three.OpenBarrier

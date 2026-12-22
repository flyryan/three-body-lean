import FlightAngleFinal

/-! Transfer the planar condition on angular momentum to every restored launch. -/
namespace Three.FlightTest
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier FlightLevel FlightAngle OpenBox SampleWindow OpenImpulse OpenPortal
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} 

theorem one (e : m.m₁=m.m₃) (o : TwinLimit.obstruction m) (a : Thin m r E ℓ n)
    (k : Scales m g d 1) (p : Sol m g v b H) (w : Window v)
    (z : OpenTransfer.seed m r n g d v b H) :
    ℓ ⋆₃ pole v = 0 :=
  FlightLevel.plane e (a.launch k p w z) (TwinLimit.intercept e o a k p w z) a.1 k p z

theorem all (e : m.m₁=m.m₃) (o : TwinLimit.obstruction m) (a : Thin m r E ℓ n)
    (k : Scales m g d 1) (p : Sol m g v b H) (w : Window v)
    (z : OpenTransfer.seed m r n g d v b H) (q : Point) :
    MixedSample.primary (Trace.ideal m r) n m g d v q (FlightAngle.test (weight m v b) v) := by
  have e₀ := convert_level a.1 k p z (one e o a k p w z)
  filter_upwards [OpenRay.late w.apart q] with s u
  intro f Q Z j
  have l := OpenBox.launch j w.apart u
  filter_upwards [l.eventually (OpenLock.restore w f),j,self_mem_nhdsWithin] with t h c d₀
  obtain ⟨w',b',H',p',i⟩ := h
  have y := c.1
  rw [← mul_smul] at y
  have j' := one e o a (OpenLock.units k d₀) p' w' (OpenLock.chosen_entry i y)
  exact (convert_level a.1 k p z j').trans e₀.symm
end
end Three.FlightTest

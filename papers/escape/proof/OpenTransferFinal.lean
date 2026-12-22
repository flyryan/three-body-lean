import OpenTransferIdeal

/-! Physical launch equations give accepted samples at all sufficiently late clocks. -/
namespace Three.OpenTransfer
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal ExitNormal ExitFamily
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple} {x w : Point} {Q Z : ℝ → Point} {h : Params → Track} {δ : ℝ}


def seed (m : Data) (r : Snapshot) (n : V ℝ) (g d : ℝ) (v b : Point) (H : Track) :=
  chosen (Trace.ideal m r) n (run m g v b H 1 d 1 0).1 (run m g v b H 1 d 1 0).2

theorem samples (sc : Scales m g d 1) (p : Sol m g v b H) (w : Window v)
    (c : TailChart.Branch m v (offset m v δ) h) (k : seed m r n g d v b H) :
    OpenEquation.samples (Trace.ideal m r) n m g d v b (offset m v δ) h := by
  have j := simultaneous (Trace.ideal m r) (ExitClock.scaled m g v b (offset m v δ) h d)
    (fun _ ep => ExitClock.yield_law p c (ExitDefect.positive sc).ne' sc.distance (tail sc p k.1.2 ep))
  filter_upwards [j,eventually_gt_atTop (1:ℝ)] with s y e
  filter_upwards [y,OpenPlanes.preserve sc p w c e k.2] with t a l
  exact ⟨⟨l.1,a⟩,l.2⟩

theorem equation (u : Thin m r E ℓ n) (sc : Scales m g d 1) (p : Sol m g v b H)
    (w : Window v) (c : TailChart.Branch m v (offset m v δ) h)
    (k : seed m r n g d v b H) :
    ∃ f : Polynomial (Polynomial ℝ), f ≠ 0 ∧
      ∀ᶠ s in atTop, SampleSwap.read (SampleLimit.atClock s)
        (OpenEquation.scalar m g v b (offset m v δ) h s) f = 0 :=
  OpenEquation.algebraic w.apart c (samples sc p w c k)
    (OpenLock.lock u sc w (u.launch sc p w k) _)

end
end Three.OpenTransfer

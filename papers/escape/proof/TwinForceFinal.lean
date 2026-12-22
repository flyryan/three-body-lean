import TwinForceMotion

/-! A symmetric comparison motion closes the second half of the polynomial test. -/
namespace Three.TwinForce
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow ExitFamily MixedRead MixedSample OpenBarrier RealPhase.Data
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {T : Point →ₗ[ℝ] Point} {B : MixedRead.Test v} {r : Snapshot} {δ : ℝ}


theorem auxiliary (a : TailAction.Good m T) (k : Scales m g d 1) (w : Window v)
    (l : ∀ x, T x=x → B.value x=B.value v) :
    MixedSample.auxiliary T m g v q B := by
  filter_upwards [OpenRay.late w.apart q] with s e
  intro f Q Z z
  exact (reflected a k w e f z).mono fun _ h => l _ h

theorem necessary (a : TailAction.Good m T) (k : Scales m g d 1)
    (p : Sol m g v b H) (w : Window v) (z : OpenTransfer.seed m r n g d v b H)
    (u : T v=v) (l : ∀ x, T x=x → B.value x=B.value v)
    (c : TailChart.Branch m v (offset m v δ) h)
    (y₀ : primary (Trace.ideal m r) n m g d v (offset m v δ) B) :
    ∃ f : ℝ → ℝ, OpenTest.primitive f ∧
      ∀ᶠ s in atTop, HasDerivAt (fun t : ℝ =>
        let X := ExitLine.line s v (offset m v δ) + t • b
        B.linear (OpenRegular.field m v g (X,U m v g X))) (f s) 0 :=
  TwinIntegral.directional c w.apart (OpenTransfer.samples k p w c z)
    (symmetric a k u (displaced a u δ) c) y₀ (auxiliary a k w l)

end
end Three.TwinForce

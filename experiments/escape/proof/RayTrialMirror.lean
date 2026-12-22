import RayTrialLocal

/-! A fixed auxiliary launch is still fixed after recovering the terminal data. -/
namespace Three.RayTrial
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RaySeed
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {ζ : Point} {T : Point →ₗ[ℝ] Point} {B : MixedRead.Test v} {Q Z : ℝ → Point} {F : Point → Prop} {E : ℝ}

lemma reflected (a : TailAction.Good m T) (k : Scales m g d 1) (w : Apart v)
    (e : Ahead v (ExitLine.line s v q)) (f : Portal m 1 (ExitLine.line s v q,v))
    (l : ∀ᶠ t in towards, MixedGraph.mirror T v q (U m v g) s t (Q t) (Z t)) :
    ∀ᶠ t in towards, T (f.W (OpenReading.test m g v Q Z t)).2 =
      (f.W (OpenReading.test m g v Q Z t)).2 := by
  have u := MixedSample.other l
  have z := (MixedRead.input_smooth w e m g).continuousAt.tendsto.comp
    (vanishes.prodMk_nhds u)
  rw [MixedRead.input_zero] at z
  filter_upwards [z.eventually (restore (F:=fun _=>True) (Eventually.of_forall fun _=>trivial) f),l,self_mem_nhdsWithin] with t j r₀ i
  obtain ⟨_,b,H,p,r⟩ := j
  exact TailFixed.velocity a (OpenLock.units k i) p (by
    erw [r]
    exact ⟨r₀.1,r₀.2.1⟩)


theorem auxiliary (a : TailAction.Good m T) (k : Scales m g d 1) (w : Apart v)
    (l : ∀ z, T z=z → B.value z=B.value v) :
    MixedSample.auxiliary T m g v q B := by
  filter_upwards [OpenRay.late w q] with s e
  intro f Q Z z
  exact (reflected a k w e f z).mono fun _ h => l _ h

end
end Three.RayTrial

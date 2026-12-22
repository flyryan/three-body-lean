import FlightTestAll

/-! One necessary algebraic primitive for the angular projection. -/
namespace Three.FlightTest
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier FlightLevel FlightAngle OpenBox SampleWindow OpenImpulse OpenPortal
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} 

def law (m : Data) (v b : Point) (g δ : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, OpenTest.primitive f ∧
    ∀ᶠ s in atTop, HasDerivAt (fun t : ℝ =>
      let X := ExitLine.line s v (offset m v δ) + t • b
      weight m v b ⋆₃ FlightAngle.delta v
        (OpenRegular.field m v g (X,U m v g X))) (f s) 0

theorem necessary (e : m.m₁=m.m₃) (o : TwinLimit.obstruction m) (a : Thin m r E ℓ n)
    (k : Scales m g d 1) (p : Sol m g v b H) (w : Window v)
    (z : OpenTransfer.seed m r n g d v b H)
    (c : TailChart.Branch m v (offset m v δ) h) :
    law m v b g δ := by
  have e₀ := convert_level a.1 k p z (one e o a k p w z)
  have l : ∀ x, ExitMirror.turn (pole v) x=x →
      weight m v b ⋆₃ pole x = weight m v b ⋆₃ pole v :=
    fun _ j => (FlightAngle.fixed w e₀ j).trans e₀.symm
  exact TwinForce.necessary (B:=FlightAngle.test (weight m v b) v)
    (reflection m _) k p w z (ExitNormal.fixed _) l c (all e o a k p w z _)

def obstruction (m : Data) :=
  ∀ (v b : Point) (g δ : ℝ), Window v → balance v=0 → FlightLevel.projected v b →
    0<g → 0<δ → law m v b g δ → ImpulseSieve.area b v .x ^ 2 = ImpulseSieve.area b v .y ^ 2

theorem heights (e : m.m₁=m.m₃) (o : TwinLimit.obstruction m)
    (u : obstruction m) (a : Thin m r E ℓ n)
    (k : Scales m g d 1) (p : Sol m g v b H) (w : Window v)
    (z : OpenTransfer.seed m r n g d v b H) :
    ImpulseSieve.area b v .x ^ 2 = ImpulseSieve.area b v .y ^ 2 := by
  obtain ⟨δ,t,h,c⟩ := OpenTest.displaced m w.apart
  exact u v b g δ w (a.launch k p w z) (TwinLimit.intercept e o a k p w z)
    (ExitDefect.positive k) t (necessary e o a k p w z c)
end
end Three.FlightTest

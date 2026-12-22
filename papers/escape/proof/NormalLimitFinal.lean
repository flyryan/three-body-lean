import NormalLimitLine

/-! The angular primitive prevents an unequal pair of normal heights. -/
namespace Three.NormalLimit
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes NormalDrive NormalPole
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

theorem obstruction (e : m.m₁=m.m₃) : FlightTest.obstruction m := by
  intro v b g δ w h j u d l
  have p:=derivative e w h j l
  obtain ⟨P,f⟩:=expression e w h (NormalChart.initial e h δ) g b
  apply (iff_squares m w h b u).mp
  exact RadialRay.zero (NormalChart.distinct e w h d.ne')
    (NormalChart.height m w h d.ne')
    (r:=fun s=>radius v (offset m v δ) s .x)
    (Eventually.of_forall (OpenHeights.quadratic w.apart (offset m v δ) .x)) f p

theorem tested (o : m.m₁=m.m₃ → TwinLimit.obstruction m) : FlightCases.tested m :=
  fun e=>⟨o e,obstruction e⟩
end
end Three.NormalLimit

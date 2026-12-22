import NormalDiffVariation

/-! Differentiate the angular reading at fixed velocity. -/
namespace Three.NormalDiff
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

def result (m : Data) (v x b : Point) (g : ℝ) :=
  scalar m v b (-output m v x b g .x) (-output m v x b g .y)

theorem measured (e : m.m₁=m.m₃) (w : Window v) (h : balance v=0)
    (j : FlightLevel.projected v b) (a : Ahead v x) (p : Shape v x l k) (g : ℝ) :
    HasDerivAt (fun t : ℝ =>
      let X := x+t • b
      weight m v b ⋆₃ FlightAngle.delta v (OpenRegular.field m v g (X,OpenImpulse.U m v g X)))
      (result m v x b g) 0 := by
  let X:=fun t : ℝ => x+t • b
  have d : HasDerivAt X b 0 := by
    simpa [X] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add x
  have o : X 0=x := by simp [X]
  have u (i : Edge) := computed w d (by rwa [o]) (l:=l) (k:=k) (by rwa [o]) m g i
  rw [o] at u
  simp only [NormalAxis.expand e h j]
  exact (((u .x).sub (u .y)).const_mul _).sub (((u .x).add (u .y)).const_mul _)
end
end Three.NormalDiff

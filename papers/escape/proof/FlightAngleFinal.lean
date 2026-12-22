import FlightAngleForm

/-! Use the same direction on every launch, with its own physical clock scale. -/
namespace Three.FlightAngle
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier FlightSpin FlightLevel
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} 

def weight (m : Data) (v b : Point) :=
  norm2 (pole v) • Jm m b v

lemma vanish (e : m.m₁=m.m₃) (o : balance v=0) (c : FlightLevel.projected v b) :
    weight m v b ⋆₃ pole v = 0 := by
  rw [weight,mul_dot,FlightLevel.along e o c,mul_zero]

lemma fixed (w : Window v) (l : n ⋆₃ pole v=0)
    (h : ExitMirror.turn (pole v) y=y) : n ⋆₃ pole y=0 := by
  obtain ⟨t,k⟩ := ExitNormal.axis w.area h
  rw [k,dot_mul,l,mul_zero]

theorem convert_level (a : r ∈ m.shell E ℓ) (k : Scales m g d 1)
    (p : Sol m g v b H) (z : OpenTransfer.seed m r n g d v b H)
    (u : ℓ ⋆₃ pole y = 0) :
    weight m v b ⋆₃ pole y = 0 := by
  have f : Jm m b v ⋆₃ pole y=0 := by
    apply mul_left_cancel₀ k.distance.ne'
    rw [←mul_dot,FlightLevel.intercept a k p z,mul_dot,u,mul_zero,mul_zero]
  rw [weight,mul_dot,f,mul_zero]

lemma reflection (m : Data) (n : V ℝ) : TailAction.Good m (ExitMirror.turn n) :=
  ⟨fun p => ExitMirror.away n p,fun v => ExitMirror.force n m v⟩
end
end Three.FlightAngle

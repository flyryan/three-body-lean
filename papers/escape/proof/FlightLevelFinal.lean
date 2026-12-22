import FlightLevelPhysical

/-! The projected intercept identities place angular momentum in the velocity plane. -/
namespace Three.FlightLevel
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier FlightSpin
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} 

def projected (v b : Point) : Prop :=
  SampleWindow.difference v b=0 ∧
    edgeAt v .x ⋆₃ edgeAt b .y = edgeAt v .y ⋆₃ edgeAt b .x

lemma along (e : m.m₁=m.m₃) (o : balance v=0) (z : projected v b) :
    Jm m b v ⋆₃ pole v = 0 := by
  have d : edgeAt v .x ⋆₃ edgeAt v .x = edgeAt v .y ⋆₃ edgeAt v .y :=
    sub_eq_zero.mp o
  have l : edgeAt b .x ⋆₃ edgeAt v .x = edgeAt b .y ⋆₃ edgeAt v .y := by
    rw [dot_comm (edgeAt b .x),dot_comm (edgeAt b .y)]
    exact sub_eq_zero.mp z.1
  have c : edgeAt b .y ⋆₃ edgeAt v .x = edgeAt b .x ⋆₃ edgeAt v .y := by
    rw [dot_comm (edgeAt b .y),dot_comm (edgeAt b .x)]
    exact z.2
  rw [edges,pole]
  simp only [at_z,add_dot,mul_dot,Jacobi.lagrange,e,d,l,c,
    dot_comm (edgeAt v .y) (edgeAt v .x)]
  ring

theorem plane (e : m.m₁=m.m₃) (o : balance v=0) (a : projected v b)
    (l : r ∈ m.shell E ℓ) (sc : Scales m g d 1)
    (p : Sol m g v b H) (z : OpenTransfer.seed m r n g d v b H) :
    ℓ ⋆₃ pole v = 0 := by
  apply mul_left_cancel₀ m.mass_pos.ne'
  rw [mul_zero,←mul_dot,←intercept l sc p z,mul_dot,along e o a,mul_zero]
end
end Three.FlightLevel

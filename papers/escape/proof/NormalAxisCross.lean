import NormalAxisSpeeds

/-! Compute the two cross products with the normal before pairing. -/
namespace Three.NormalAxis
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} 

lemma with_normal (e : m.m₁=m.m₃) (v b : Point) :
    pole v ×₃ Jm m b v =
      (m.m₁*m.m₂) • (0-area b v .x • edgeAt v .x) +
      (m.m₂*m.m₁) • (0-area b v .y • edgeAt v .y) +
      (m.m₁*m.m₁) • (0-(area b v .x+area b v .y) • edgeAt v .z) := by
  have a : pole v ⋆₃ edgeAt b .z = area b v .x+area b v .y := by
    rw [at_z,dot_add,ImpulseSieve.area,ImpulseSieve.area]
  rw [edges]
  simp only [cross_sum,cross_scaled,double_cross,pole_perp,a,zero_smul,←e]
  rfl

lemma with_delta (v y : Point) :
    pole v ×₃ delta v y =
      (0-area y v .x • edgeAt v .y)+(area y v .y • edgeAt v .x-0) := by
  simp only [delta,cross_sum,double_cross,pole_perp,zero_smul]
  rfl

lemma pair (e : m.m₁=m.m₃) (h : balance v=0) (a : FlightLevel.projected v b) (y : Point) :
    weight m v b ⋆₃ delta v y =
      (pole v ×₃ Jm m b v) ⋆₃ (pole v ×₃ delta v y) := by
  rw [FlightAngle.weight,mul_dot,norm2,Jacobi.lagrange,FlightLevel.along e h a,mul_zero,sub_zero]
end
end Three.NormalAxis

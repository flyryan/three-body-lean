import NormalAxisCross

/-! The angular reading factors through the two normal components. -/
namespace Three.NormalAxis
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} 

def scalar (m : Data) (v b : Point) (s t : ℝ) :=
  m.m₁*(2*m.m₁+m.m₂)*mid v*(area b v .x+area b v .y)*(s-t) -
    m.m₁*m.m₂*side v*(area b v .x-area b v .y)*(s+t)

theorem expand (e : m.m₁=m.m₃) (h : balance v=0) (a : FlightLevel.projected v b) (y : Point) :
    weight m v b ⋆₃ delta v y = scalar m v b (area y v .x) (area y v .y) := by
  rw [pair e h a,with_normal e,with_delta,scalar]
  simp only [mid,side,ImpulseSieve.speed,norm2,at_z,add_dot,dot_add,mul_dot,dot_mul,
    sub_dot,dot_sub,dot_zero,zero_dot,fixed h,dot_comm (edgeAt v .y) (edgeAt v .x)]
  ring
end
end Three.NormalAxis

import RadialCheckFinal

/-! Squared sizes of the two orthogonal components of a tied pair. -/
namespace Three.NormalAxis
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} 

def mid (v : Point) := (speed v .x+edgeAt v .x ⋆₃ edgeAt v .y)/2
def side (v : Point) := (speed v .x-edgeAt v .x ⋆₃ edgeAt v .y)/2

lemma total (v : Point) : mid v+side v=speed v .x := by
  unfold mid side
  ring

lemma fixed (h : balance v=0) :
    edgeAt v .y ⋆₃ edgeAt v .y=edgeAt v .x ⋆₃ edgeAt v .x :=
  (sub_eq_zero.mp h).symm

lemma end_x (v : Point) : edgeAt v .x ⋆₃ edgeAt v .z=2*mid v := by
  rw [at_z,dot_add,mid,ImpulseSieve.speed,norm2]
  ring

lemma end_y (h : balance v=0) : edgeAt v .y ⋆₃ edgeAt v .z=2*mid v :=
  (OpenEqual.dot_equal h).symm.trans (end_x v)

lemma last (h : balance v=0) : speed v .z=4*mid v := by
  change edgeAt v .z ⋆₃ edgeAt v .z=_
  calc
    _ = (edgeAt v .x+edgeAt v .y) ⋆₃ edgeAt v .z := by rw [at_z]
    _ = _ := by rw [add_dot,end_x,end_y h];ring

lemma size_pos (w : Window v) (i : Edge) : 0<speed v i :=
  (RealPhase.sq_nonneg _).lt_of_ne (speed_ne w.apart i).symm

lemma mid_pos (w : Window v) (h : balance v=0) : 0<mid v := by
  linarith only [size_pos w .z,last h]

lemma side_pos (w : Window v) (h : balance v=0) : 0<side v := by
  have a : 0<pole v ⋆₃ pole v :=
    (RealPhase.sq_nonneg _).lt_of_ne (self_ne w.area).symm
  have k : pole v ⋆₃ pole v=4*mid v*side v := by
    simp only [pole,Jacobi.lagrange,mid,side,ImpulseSieve.speed,norm2,fixed h,
      dot_comm (edgeAt v .y) (edgeAt v .x)]
    ring
  rw [k] at a
  exact pos_of_mul_pos_right a (mul_nonneg (by norm_num) (mid_pos w h).le)
end
end Three.NormalAxis

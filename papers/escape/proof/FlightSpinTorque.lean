import TwinLimitFinal

/-! The mass-scaled relative angular momentum and cancellation of torque. -/
namespace Three.FlightSpin
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} 

abbrev Jm (m : Data) (x y : Point) := Closure.angular m x y

lemma edges (m : Data) (x y : Point) :
    Jm m x y = (m.m₁*m.m₂) • (edgeAt x .x ×₃ edgeAt y .x) +
      (m.m₂*m.m₃) • (edgeAt x .y ×₃ edgeAt y .y) +
      (m.m₁*m.m₃) • (edgeAt x .z ×₃ edgeAt y .z) := by
  have a (w : Point) : Ruler.x w = edgeAt w .x := funext fun i => (at_x w i).symm
  have c (w : Point) : Ruler.y w = edgeAt w .y := funext fun i => (at_y w i).symm
  simp only [Jm,Closure.angular,Sphere.spin,Ruler.rot,RingHom.id_apply,a,c,at_z]

lemma force (m : Data) (v : Point) : Jm m v (A m v)=0 := by
  rw [edges]
  simp only [relative_torque,torque,smul_smul,←add_smul]
  rw [show m.m₁*m.m₂*(m.m₃*(invCube v .y-invCube v .z))+
      m.m₂*m.m₃*(m.m₁*(invCube v .z-invCube v .x))+
      m.m₁*m.m₃*(m.m₂*(invCube v .x-invCube v .y))=0 by ring,zero_smul]

lemma reverse (m : Data) (v : Point) : Jm m (A m v) v=0 := by
  exact (Closure.skew m (A m v) v).trans ((congrArg Neg.neg (force m v)).trans neg_zero)

lemma same (m : Data) (v : Point) : Jm m v v=0 := by
  simp only [edges,cross_self,smul_zero,add_zero]

lemma cont (m : Data) : Continuous (fun z : State => Jm m z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [edges,at_z,cross,at_x,at_y] <;> fun_prop

lemma right (m : Data) (v x b : Point) (t : ℝ) :
    Jm m v (x+t • b) = Jm m v x + t • Jm m v b :=
  Sphere.spin_change m (RingHom.id ℝ) v x b t

lemma scale (m : Data) (v x : Point) (t : ℝ) :
    Jm m v (t • x) = t • Jm m v x :=
  Sphere.spinScale m (RingHom.id ℝ) v x t
end
end Three.FlightSpin

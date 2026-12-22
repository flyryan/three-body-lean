import ExitWitnessScale

/-! Recover any inertial drift without changing the acceleration. -/
namespace Three.ExitWitness
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitScalene RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {d : ℝ} {p u : ℝ→Triple} {w : Triple}


def move (c : V ℝ) (p : Triple) : Triple := ⟨p.a+c,p.b+c,p.c+c⟩

lemma pair (c : V ℝ) (p : Triple) : (move c p).pair=p.pair := by
  simp [move,Triple.pair]

lemma acceleration (m : Data) (c : V ℝ) (p : Triple) :
    m.acceleration (move c p)=m.acceleration p := by
  simp [move,Data.acceleration]

theorem newton (c : m.Motion I z) (d : V ℝ) :
    Newton m I (fun t=>move (t • d) (m.body (z t).1)) (fun t=>move d (m.body (z t).2)) := by
  refine ⟨c.op,c.interval,?_,?_,?_⟩
  · intro t h
    rw [←Triple.admissible,pair,body_pair]
    exact c.ok _ h
  · intro t h
    have k := c.lift.first t h
    have a (i : Fin 3) : HasDerivAt (fun t:ℝ=>t*d i) (d i) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (d i)
    exact ⟨fun i=>(k.a i).fun_add (a i),fun i=>(k.b i).fun_add (a i),fun i=>(k.c i).fun_add (a i)⟩
  · intro t h
    have k := c.lift.second t h
    rw [acceleration]
    exact ⟨fun i=>(k.a i).add_const (d i),fun i=>(k.b i).add_const (d i),
      fun i=>(k.c i).add_const (d i)⟩

lemma reconstruct (m : Data) (w : Triple) :
    move (w.a - (m.body w.pair).a) (m.body w.pair)=w := by
  ext i <;> simp only [move,body,w.ex,w.ey,Pi.add_apply,Pi.sub_apply] <;> ring

end
end Three.ExitWitness

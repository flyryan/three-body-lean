import ExitFormRing

/-! Any linear functional of position or velocity has a phase representative. -/
namespace Three.ExitForm
noncomputable section
open RealPhase ExitWave ExitPlane ExitLine ExitKernel ExitAngle ExitImpulse ExitSensor 
variable {v b q : Point} {m : Data} {d s t δ g : ℝ} {f k : Point → Point → ℝ}


def linear (L : Observe) (w : Idx → Phase) :=
  ∑ i, w i * sc (L (Pi.single i 1))

lemma value (L : Observe) (w : Idx → Phase) {z : State} (a : Apart z.1)
    (x : Point) (r : ∀ i,RealPhase.observe z (w i)=x i) :
    RealPhase.observe z (linear L w)=L x := by
  have h := congrArg L (Patch.expand x)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simp only [linear,map_sum,map_mul,r,const_eval a]
  exact h

lemma pos (e : 0<d) (v : Point) (L : Observe) : Rep d v (fun x _=>L x) := by
  refine ⟨linear L (fun i=>sc d⁻¹ * position i),fun x y r=>?_⟩
  have a : Apart ((d • x,y) : State).1 := PathForce.apart_smul e.ne' r.apart
  apply value _ _ a
  intro i
  have w : RealPhase.observe (d • x,y) (position i)=d*x i := by
    rw [RealPhase.observe,position,sample_eq a,at_C,value_Q]
    rfl
  rw [map_mul,w,const_eval a,inv_mul_cancel_left₀ e.ne']

lemma vel (e : 0<d) (v : Point) (L : Observe) : Rep d v (fun _ y=>L y) := by
  refine ⟨linear L velocity,fun x y r=>?_⟩
  have a : Apart ((d • x,y) : State).1 := PathForce.apart_smul e.ne' r.apart
  apply value _ _ a
  intro i
  rw [RealPhase.observe,velocity,sample_eq a,at_X]

end
end Three.ExitForm

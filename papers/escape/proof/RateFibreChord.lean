import RateFibreKinetic

/-! Torque, center of mass and the chosen plane persist on a momentum chord. -/
namespace Three.RateFibre
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot}


variable {z : PairV}

lemma centered (k : m.Centered u) (z : PairV) (t : ℝ) :
    m.Centered (step m u z t) := by
  have y:=m.launch_center z.1 z.2
  simp only [Centered,step,smul_add,smul_comm _ t]
  have e:=congrArg₂ (·+·) k (congrArg (t • ·) y)
  rw [smul_add,smul_add,smul_zero,zero_add] at e
  refine Eq.trans ?_ e
  abel

lemma spin (m : Data) (q u : Triple) (z : PairV) (t : ℝ) :
    m.angular q (step m u z t)=m.angular q u+t • torque q z := by
  have h : torque q z=m.angular q (m.launchV z.1 z.2) := (m.launch_angle _ _ _).symm
  rw [h]
  simp only [angular,step,cross_sum,cross_scaled,smul_add,smul_comm _ t]
  abel

lemma inside (m : Data) (h : inPlane n (q,u)) (b : legal q n z) (t : ℝ) :
    inPlane n (q,step m u z t) := by
  have r:=plane_vel m b.2.1 b.2.2
  refine ⟨h.1,h.2.1,?_,?_⟩
  · simp only [step,add_sub_add_comm,←smul_sub,add_dot,mul_dot,
      show (u.b-u.a) ⋆₃ n=0 from h.2.2.1,r.1,mul_zero,zero_add]
  simp only [step,add_sub_add_comm,←smul_sub,add_dot,mul_dot,
    show (u.c-u.b) ⋆₃ n=0 from h.2.2.2,r.2,mul_zero,zero_add]

lemma next (o : (q,u)∈slice m E ℓ n) (b : legal q n z) (p : power u z≠0) :
    ∃ t : ℝ,t≠0 ∧ (q,step m u z t)∈slice m E ℓ n := by
  have d : z≠0 := fun e=>p (by rw [e];simp [power])
  have g:=(positive m d).ne'
  let t:= -power u z/m.cost z.1 z.2
  have f : t*m.cost z.1 z.2= -power u z := div_mul_cancel₀ _ g
  refine ⟨t,div_ne_zero (neg_ne_zero.mpr p) g,⟨⟨o.1.1.1,o.1.1.2.1,
    centered o.1.1.2.2 z t⟩,?_,?_⟩,inside m o.2 b t⟩
  · change m.energy q (step m u z t)=E
    rw [energy,kinetic,f,add_neg_cancel,mul_zero,add_zero]
    exact o.1.2.1
  change m.angular q (step m u z t)=ℓ
  rw [spin,b.1,smul_zero,add_zero]
  exact o.1.2.2

end
end Three.RateFibre

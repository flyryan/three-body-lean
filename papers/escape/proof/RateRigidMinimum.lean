import RateRigidLine

/-! At an instantaneous rotation every other centered velocity with the same angular momentum costs strictly more kinetic energy. -/
namespace Three.RateRigid
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap RateFibre
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot}


lemma change_of_rate (c : m.Centered u) (d : m.Centered v) :
    ∃ z : PairV,step m u z 1=v := by
  let z : PairV := (m.m₁ • (u.a-v.a),m.m₃ • (v.c-u.c))
  have x : (step m u z 1).a=v.a := by
    simp only [step,launchV,z,one_smul,neg_smul,inv_smul_smul₀ m.h₁.ne']
    abel
  have y : (step m u z 1).c=v.c := by
    simp only [step,launchV,z,one_smul,inv_smul_smul₀ m.h₃.ne']
    abel
  refine ⟨z,Triple.ext x ?_ y⟩
  have t:=(centered c z 1).trans d.symm
  rw [x,y] at t
  exact smul_right_injective _ m.h₂.ne' (add_left_cancel (add_right_cancel t))

lemma annihilates (h : instant q u) {z : PairV} (k : torque q z=0) : power u z=0 := by
  obtain ⟨w,r,s⟩:=h
  have neg_dot (x y : V ℝ) : (-x) ⋆₃ y= -(x ⋆₃ y) := by simp [dot3];ring
  rw [power,r,s,cross_flip,cross_flip (q.c-q.b),neg_dot,neg_dot,←dot_cycle,
    ←dot_cycle,←neg_add,←dot_add,show (q.b-q.a) ×₃ z.1+(q.c-q.b) ×₃ z.2=0 from k,
    dot_zero,neg_zero]

theorem minimum (h : instant q u) (c : m.Centered u) (d : m.Centered v)
    (a : m.angular q v=m.angular q u) (b : v≠u) : m.kinetic u<m.kinetic v := by
  obtain ⟨z,e⟩:=change_of_rate c d
  have l : z≠0 := by
    intro r
    apply b
    rw [←e,r]
    simp [step,launchV]
  rw [←e,RateFibre.spin,one_smul,add_eq_left] at a
  rw [←e,RateFibre.kinetic,annihilates h a,zero_add,one_mul,one_mul]
  exact lt_add_of_pos_right _ (positive m l)

end
end Three.RateRigid

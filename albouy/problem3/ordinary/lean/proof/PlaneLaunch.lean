import PlaneOpen

/-! Centered positions, admissible velocities and the missing angular component. -/
namespace Three.RealPhase.Data.Plane
noncomputable section
variable (m : Data) (z : Params)
def tri := m.body (pack (x z) (y z))
def b (t : ℝ) := q z + t • y z
def launch (t : ℝ) : Snapshot := (tri m z,m.launchV (p z) (b z t))

lemma tri_x : (tri m z).b-(tri m z).a=x z := by
  rw [←Triple.ex,tri,m.body_pair]
  exact funext fun _ => at_x _ _
lemma tri_y : (tri m z).c-(tri m z).b=y z := by
  rw [←Triple.ey,tri,m.body_pair]
  exact funext fun _ => at_y _ _
lemma tri_z : (tri m z).c-(tri m z).a=x z+y z := by
  rw [←tri_x m z,←tri_y m z]
  abel

variable {m z} {h : ℝ} (k : Accept m h z)
include k
lemma Accept.apart : (tri m z).apart := by
  have n := k.nx
  have u := k.ny
  have r := k.nz
  rw [←tri_x m z] at n
  rw [←tri_y m z] at u
  rw [←tri_z m z] at r
  exact ⟨(sub_ne_zero.mp n).symm,(sub_ne_zero.mp u).symm,(sub_ne_zero.mp r).symm⟩

lemma Accept.valid (t : ℝ) : m.Valid (launch m z t) :=
  ⟨k.apart,m.body_centered _,m.launch_center _ _⟩

lemma Accept.choose : ∃ t : ℝ,
    m.energy (tri m z) (m.launchV (p z) (b z t))=h ∧ m.secondV (p z) (b z t) ⋆₃ y z≠0 := by
  have hy := Real.sqrt_pos.mpr (norm_positive k.ny)
  have hz := Real.sqrt_pos.mpr (norm_positive k.nz)
  have v : m.cost (p z) (q z)<h+m.potential (tri m z) := by
    rw [potential,tri_x,tri_y,tri_z]
    exact k.room.trans (add_lt_add_right
      ((lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos m.hG m.h₂) m.h₃) hy)).trans
        (lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos m.hG m.h₁) m.h₃) hz))) _)
  obtain ⟨t,_,a,r⟩ := m.choose_second k.ny v
  exact ⟨t,sub_eq_iff_eq_add.mpr a,r⟩

lemma Accept.angle (t : ℝ) : m.angular (tri m z) (m.launchV (p z) (b z t))=0 := by
  rw [m.launch_angle,tri_x,tri_y,b,cross_sum,cross_scaled,cross_self,smul_zero,add_zero]
  have u := k.x1.ne'
  have w := k.y1.ne'
  funext i
  fin_cases i <;> simp [cross,x,y,p,q] <;> field_simp <;> ring

lemma Accept.flat : x z 1*y z 2-x z 2*y z 1=0 := by
  have u := k.x1.ne'
  simp [x,y]
  field_simp
  ring

lemma Accept.tangent (t) :
    let v := m.launchV (p z) (b z t)
    (v.b-v.a) 1*y z 2+x z 1*(v.c-v.b) 2-((v.b-v.a) 2*y z 1+x z 2*(v.c-v.b) 1)=0 := by
  have u := k.x1.ne'
  simp [launchV,b,p,q,x,y]
  field_simp
  ring

end
end Three.RealPhase.Data.Plane

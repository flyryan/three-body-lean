import Components

/-! Cartesian positions and velocities in the center-of-mass frame. Every
pair of edge columns has one and only one centered representative. -/
namespace Three.RealPhase
noncomputable section

@[ext] structure Triple where
  a : V ℝ
  b : V ℝ
  c : V ℝ

def Triple.pair (p : Triple) : Point := pack (p.b-p.a) (p.c-p.b)
def Triple.apart (p : Triple) := p.a≠p.b ∧ p.b≠p.c ∧ p.a≠p.c
def len (x : V ℝ) := Real.sqrt (x ⋆₃ x)
lemma length_pos_iff (x : V ℝ) : len x≠0 ↔ x≠0 := by
  constructor
  · rintro a rfl;exact a (by simp [len])
  · intro n z
    have t := Real.mul_self_sqrt (sq_nonneg x)
    rw [show Real.sqrt (x ⋆₃ x)=0 from z,zero_mul] at t
    have u := (add_eq_zero_iff_of_nonneg
      (add_nonneg (mul_self_nonneg (x 0)) (mul_self_nonneg (x 1)))
      (mul_self_nonneg (x 2))).mp t.symm
    have v := (add_eq_zero_iff_of_nonneg
      (mul_self_nonneg (x 0)) (mul_self_nonneg (x 1))).mp u.1
    apply n
    funext i
    fin_cases i
    · exact mul_self_eq_zero.mp v.1
    · exact mul_self_eq_zero.mp v.2
    · exact mul_self_eq_zero.mp u.2

lemma Triple.ex (p : Triple) : edgeAt p.pair .x=p.b-p.a := funext fun _ => at_x _ _
lemma Triple.ey (p : Triple) : edgeAt p.pair .y=p.c-p.b := funext fun _ => at_y _ _
lemma Triple.ez (p : Triple) : edgeAt p.pair .z=p.c-p.a := by
  rw [at_z,p.ex,p.ey]
  funext i;simp

lemma Triple.dist_x (p : Triple) : dist p.pair .x=len (p.b-p.a) := by rw [dist,p.ex];rfl
lemma Triple.dist_y (p : Triple) : dist p.pair .y=len (p.c-p.b) := by rw [dist,p.ey];rfl
lemma Triple.dist_z (p : Triple) : dist p.pair .z=len (p.c-p.a) := by rw [dist,p.ez];rfl

lemma Triple.admissible (p : Triple) : Apart p.pair ↔ p.apart := by
  have u : dist p.pair .x≠0 ↔ p.a≠p.b := by
    rw [p.dist_x,length_pos_iff,sub_ne_zero,ne_comm]
  have v : dist p.pair .y≠0 ↔ p.b≠p.c := by
    rw [p.dist_y,length_pos_iff,sub_ne_zero,ne_comm]
  have w : dist p.pair .z≠0 ↔ p.a≠p.c := by
    rw [p.dist_z,length_pos_iff,sub_ne_zero,ne_comm]
  exact ⟨fun h => ⟨u.mp (h .x),v.mp (h .y),w.mp (h .z)⟩,
    fun ⟨a,b,c⟩ e => by cases e; exact u.mpr a;exact v.mpr b;exact w.mpr c⟩

namespace Data
variable (m : Data)

def mass := m.m₁+m.m₂+m.m₃
lemma mass_pos : 0<m.mass := add_pos (add_pos m.h₁ m.h₂) m.h₃
def Centered (p : Triple) := m.m₁ • p.a+m.m₂ • p.b+m.m₃ • p.c=0
def body (q : Point) : Triple :=
  let x := edgeAt q .x
  let y := edgeAt q .y
  let a := -(m.mass⁻¹ • ((m.m₂+m.m₃) • x+m.m₃ • y))
  ⟨a,a+x,a+x+y⟩

lemma body_pair (q : Point) : (m.body q).pair=q := by
  funext i
  cases i with
  | inl j => simp [Triple.pair,body,pack,at_x]
  | inr j => simp [Triple.pair,body,pack,at_y]
lemma body_centered (q : Point) : m.Centered (m.body q) := by
  have k := m.mass_pos.ne'
  unfold mass at k
  funext j
  simp only [body,mass,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Pi.zero_apply,smul_eq_mul]
  field_simp
  ring

lemma centered_at {p : Triple} (h : m.Centered p) (j) :
    m.m₁*p.a j+m.m₂*p.b j+m.m₃*p.c j=0 := congrFun h j
lemma centered_body {p : Triple} (h : m.Centered p) : m.body p.pair=p := by
  have a : (m.body p.pair).a=p.a := by
    have k := m.mass_pos.ne'
    unfold mass at k
    funext j
    simp only [body,mass,p.ex,p.ey,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    field_simp
    linear_combination -(m.centered_at h j)
  have b : (m.body p.pair).b=p.b := by
    change (m.body p.pair).a+edgeAt p.pair .x=p.b
    rw [a,p.ex,add_sub_cancel]
  have c : (m.body p.pair).c=p.c := by
    change (m.body p.pair).b+edgeAt p.pair .y=p.c
    rw [b,p.ey,add_sub_cancel]
  exact Triple.ext a b c

def coordinate_equiv : {p // m.Centered p} ≃ Point where
  toFun p := p.val.pair
  invFun q := ⟨m.body q,m.body_centered q⟩
  left_inv p := Subtype.ext (m.centered_body p.property)
  right_inv := m.body_pair

end Data
end
end Three.RealPhase

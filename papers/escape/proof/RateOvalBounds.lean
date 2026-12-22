import RateOneFinal

/-! Each of the first two relative velocities is bounded by the mass form. -/
namespace Three.RateOval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateInput
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


lemma part (u : V ℝ) (i : Fin 3) : u i ^ 2 ≤ u ⋆₃ u := by
  rw [dot3]
  fin_cases i <;> norm_num <;> nlinarith [sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]

def coefficient (m : Data) : Idx → ℝ :=
  Sum.elim (fun _=>m.m₁*m.m₂) (fun _=>m.m₂*m.m₃)

lemma positive (m : Data) (i : Idx) : 0<coefficient m i := by
  cases i
  · exact mul_pos m.h₁ m.h₂
  exact mul_pos m.h₂ m.h₃

lemma bound (m : Data) (v : Point) (i : Idx) :
    coefficient m i * (v i)^2 ≤ Oval.weight m (RingHom.id ℝ) v v := by
  have a (e : Edge) := Umbilic.nn (Axial.B e v)
  have b := mul_nonneg (mul_pos m.h₁ m.h₃).le (a .z)
  unfold Oval.weight
  simp only [RingHom.id_apply]
  cases i with
  | inl j =>
    have c := mul_le_mul_of_nonneg_left (part (Axial.B .x v) j) (mul_pos m.h₁ m.h₂).le
    exact c.trans ((le_add_of_nonneg_right
      (mul_nonneg (mul_pos m.h₂ m.h₃).le (a .y))).trans (le_add_of_nonneg_right b))
  | inr j =>
    have c := mul_le_mul_of_nonneg_left (part (Axial.B .y v) j) (mul_pos m.h₂ m.h₃).le
    exact c.trans ((le_add_of_nonneg_left
      (mul_nonneg (mul_pos m.h₁ m.h₂).le (a .x))).trans (le_add_of_nonneg_right b))

def edgeCap (m : Data) (E : ℝ) : Point :=
  fun i => E / coefficient m i + 1

lemma box (m : Data) (w : Point) (q : Triple) (e : m.energy q (m.body w)=h) :
    let b := edgeCap m (2*m.mass*(h+m.potential q))
    w∈Icc (-b) b := by
  have k := Oval.ordinary m (m.body_centered w)
  have e' : m.kinetic (m.body w)=h+m.potential q := sub_eq_iff_eq_add.mp e
  rw [m.body_pair,e'] at k
  have c (i : Idx) : (w i)^2≤2*m.mass*(h+m.potential q)/coefficient m i :=
    (le_div_iff₀' (positive _ _)).mpr ((bound _ _ _).trans k.le)
  constructor
  · intro i
    change -(2*m.mass*(h+m.potential q)/coefficient m i + 1)≤w i
    nlinarith [c i,_root_.sq_nonneg (w i+1)]
  intro i
  change w i≤2*m.mass*(h+m.potential q)/coefficient m i + 1
  nlinarith [c i,_root_.sq_nonneg (w i-1)]

end
end Three.RateOval

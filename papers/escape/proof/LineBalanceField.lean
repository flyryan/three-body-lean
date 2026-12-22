import LineBalanceDivide

/-! The degree-five test applies over any real subfield containing the masses. -/
namespace Three.LineBalance
noncomputable section
open Polynomial
variable {a b c t q : ℝ}


theorem Root.separate (r : Root a b c t) {K : Subfield ℝ} (ha : a∈K) (hb : b∈K)
    (hc : c∈K) (h : Five K t) : Separate a b c t := by
  intro i j k l y
  let U := (i:ℝ)*(a+b)
  let V := (j:ℝ)*c
  let W := (k:ℝ)*(b+c)
  let Z := (l:ℝ)*(a+c)
  let M := (i:ℝ)
  let L := b*M/(a+b)
  have pn := add_pos r.left r.middle
  have pm : U = (a+b)*M := mul_comm _ _
  have pl : b*M=(a+b)*L := by unfold L; field_simp
  have z : relation U V W Z t = 0 := by
    have ht := r.ratio
    unfold relation U V W Z
    unfold Δ at y
    field_simp at y
    linear_combination y
  have u : U∈K := K.mul_mem (K.intCast_mem i) (K.add_mem ha hb)
  have v : V∈K := K.mul_mem (K.intCast_mem j) hc
  have w : W∈K := K.mul_mem (K.intCast_mem k) (K.add_mem hb hc)
  have f : Z∈K := K.mul_mem (K.intCast_mem l) (K.add_mem ha hc)
  have m : M∈K := K.intCast_mem i
  have g : L∈K := K.div_mem (K.mul_mem hb m) (K.add_mem ha hb)
  have o := coefficients r pm pl z
  have two : (2:ℝ)∈K := by simp
  have three : (3:ℝ)∈K := by simp
  have kb := K.add_mem hb hc
  have k₁ := K.add_mem (K.mul_mem three ha) hb
  have k₂ := K.add_mem (K.mul_mem three ha) (K.mul_mem two hb)
  have k₃ := K.add_mem hb (K.mul_mem three hc)
  have k₄ := K.add_mem (K.mul_mem two hb) (K.mul_mem three hc)
  obtain ⟨e,_,_,d,n⟩ := h _ _ _ _ _
    (K.sub_mem (K.sub_mem (K.mul_mem three u) (K.mul_mem k₁ m)) (K.mul_mem k₂ g))
    (K.sub_mem (K.add_mem (K.add_mem (K.add_mem (K.add_mem u (K.mul_mem two v)) w) f) (K.mul_mem k₃ m))
      (K.mul_mem k₁ g))
    (K.add_mem (K.add_mem (K.add_mem (K.mul_mem three v) (K.mul_mem three w)) (K.mul_mem k₄ m))
      (K.mul_mem k₃ g))
    (K.add_mem (K.add_mem (K.add_mem v (K.mul_mem three w)) (K.mul_mem kb m)) (K.mul_mem k₄ g))
    (K.add_mem w (K.mul_mem kb g)) o
  have q := vanishing r.left r.middle pm pl e d n
  exact_mod_cast (mul_eq_zero.mp q).resolve_right r.right.ne'

end
end Three.LineBalance

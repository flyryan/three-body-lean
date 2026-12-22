import SampleSwapFinal

/-! Partial derivatives after specialization and evaluation along a coordinate line. -/
namespace Three.SampleCritical
noncomputable section
open MvPolynomial Filter Topology SampleSwap
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


omit [Fintype ι] in
def move [DecidableEq ι] (x : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ :=
    fun j => x j + if j=i then t else 0

omit [Fintype ι] in
@[simp] theorem move_zero [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    move x i 0 = x := by ext; simp [move]

omit [Fintype ι] in
lemma along_move [DecidableEq ι] (x : ι → ℝ) (i j : ι) :
    HasDerivAt (fun t => move x i t j) (if j=i then (1:ℝ) else 0) 0 := by
  by_cases h : j=i
  · simpa only [move,ite_eq_left h] using (hasDerivAt_id' (0:ℝ)).const_add (x j)
  · simpa only [move,ite_eq_right h,add_zero] using hasDerivAt_const (0:ℝ) (x j)

omit [Fintype ι] in
lemma partial_move [DecidableEq ι] (φ : R →+* ℝ) (f : MvPolynomial ι R)
    (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => eval₂Hom φ (move x i t) f) (eval₂Hom φ x (pderiv i f)) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂Hom_C,pderiv_C,map_zero]
    exact hasDerivAt_const _ _
  | add _ _ u v => simp only [map_add]; exact u.add v
  | mul_X f j h =>
    have e := h.mul (along_move x i j)
    simp only [move_zero] at e
    by_cases k : j=i <;>
      simp only [pderiv_mul,map_add,map_mul,pderiv_X,Pi.single_apply,eval₂Hom_X',
        ite_eq_left,k,map_one] at e ⊢ <;> exact e

end
end Three.SampleCritical

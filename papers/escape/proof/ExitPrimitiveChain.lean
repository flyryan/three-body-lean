import ExitRowsFinal

/-! Chain rule in any number of coordinates. -/
namespace Three.ExitPrimitive
noncomputable section
open MvPolynomial ExitRate ExitRows ExitLift
variable {E ι : Type} [Field E] [Fintype ι] {s : E} {D W : E → E} {k : ℝ →+* E}
  {f : ι → E} {φ : MvPolynomial ι ℝ →+* E}


def slope (φ : MvPolynomial ι ℝ →+* E) (v : ι → E) (p : MvPolynomial ι ℝ) :=
  ∑ i,φ (pderiv i p) * v i

lemma rule (φ : MvPolynomial ι ℝ →+* E) (v : ι → E) :
    Rule φ (slope φ v) := by
  constructor
  · intro p q
    simp only [slope,map_add,add_mul,Finset.sum_add_distrib]
  · intro p q
    simp only [slope,pderiv_mul,map_add,map_mul,add_mul,Finset.sum_add_distrib,
      Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

lemma slot (v : ι → E) (i : ι) : slope φ v (X i)=v i := by
  classical
  unfold slope
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [pderiv_X_of_ne h.symm,map_zero,zero_mul]
  · simp

lemma chain (l : Law D) (c : ∀ r,D (φ (C r))=0) (p : MvPolynomial ι ℝ) :
    D (φ p)=slope φ (D ∘ φ ∘ X) p := by
  have h:=rule φ (D ∘ φ ∘ X)
  induction p using MvPolynomial.induction_on with
  | C r => rw [c];simp [slope]
  | add p q a b => rw [map_add,l.add,h.add,a,b]
  | mul_X p i a => rw [map_mul,prodD l,h.mul,a,slot];rfl

end
end Three.ExitPrimitive

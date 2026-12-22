import ExitPrimitiveValues

/-! Every formal partial derivative of a relation is again a relation. -/
namespace Three.ExitPrimitive
noncomputable section
open MvPolynomial ExitRate ExitRows ExitLift
variable {E ι : Type} [Field E] [Fintype ι] {s : E} {D W : E → E} {k : ℝ →+* E}
  {f : ι → E} {φ : MvPolynomial ι ℝ →+* E}


theorem gradient (h : Clock k D s) (g : ∀ i,rigid D s (D (f i)))
    (e : separates D s f) {p : Tests ι} (z : read k s f p=0) (i : Option ι) :
    read k s f (pderiv i p) = 0 := by
  have a : relation D s f (fun j=>read k s f (pderiv (some j) p)) := by
    intro W w
    have b:=differentiate s f w.1 (fun r=>w.2.1 _ (h.real r)) p
    rw [z,w.1.zero,w.2.2,mul_zero,zero_add] at b
    exact b.symm
  have b:=independent h.law h.step g e a
  cases i with
  | some j => exact b j
  | none =>
    have c:=differentiate s f h.law h.real p
    simp only [z,h.law.zero,h.step,mul_one,b,zero_mul,Finset.sum_const_zero,add_zero] at c
    exact c.symm

end
end Three.ExitPrimitive

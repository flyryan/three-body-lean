import DivisorCut

/-! Degree one for each side factor and its perpendicular. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable (M : P.Model ι.range)
include M


lemma xi (i) : Low ι P.cols (P.ξ i) :=
  (col ι P.cols 0).linear (col ι P.cols 1) (M.a i) (M.b i)

lemma eta (i) : Low ι P.cols (P.η i) :=
  (col ι P.cols 2).linear (col ι P.cols 3) (M.a i) (M.b i)

lemma perp₁ (i) : Low ι P.cols (P.Jξ i) := by
  rw [Jξ,sub_eq_add_neg,←neg_mul]
  exact (col ι P.cols 1).linear (col ι P.cols 0) (M.a i) (ι.range.neg_mem (M.b i))

lemma perp₂ (i) : Low ι P.cols (P.Jη i) := by
  rw [Jη,sub_eq_add_neg,←neg_mul]
  exact (col ι P.cols 3).linear (col ι P.cols 2) (M.a i) (ι.range.neg_mem (M.b i))

end
end Three.Divisor

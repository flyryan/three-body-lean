import ExitPrimitiveChain

/-! Use the clock first and the primitive readings in the other slots. -/
namespace Three.ExitPrimitive
noncomputable section
open MvPolynomial ExitRate ExitRows ExitLift
variable {E ι : Type} [Field E] [Fintype ι] {s : E} {D W : E → E} {k : ℝ →+* E}
  {f : ι → E} {φ : MvPolynomial ι ℝ →+* E}


abbrev Tests (ι : Type) := MvPolynomial (Option ι) ℝ

def read (k : ℝ →+* E) (s : E) (f : ι → E) : Tests ι →+* E :=
  eval₂Hom k (fun i=>i.elim s f)

omit [Fintype ι] in
lemma constant (k : ℝ →+* E) (s : E) (f : ι → E) (a : ℝ) :
    read k s f (C a)=k a := eval₂Hom_C _ _ _

omit [Fintype ι] in
lemma date (k : ℝ →+* E) (s : E) (f : ι → E) :
    read k s f (X none)=s := eval₂Hom_X' _ _ _

omit [Fintype ι] in
lemma coord (k : ℝ →+* E) (s : E) (f : ι → E) (i : ι) :
    read k s f (X (some i))=f i := eval₂Hom_X' _ _ _

lemma differentiate (s : E) (f : ι → E) (l : Law D) (c : ∀ t,D (k t)=0)
    (p : Tests ι) : D (read k s f p) =
      read k s f (pderiv none p) * D s +
      ∑ i, read k s f (pderiv (some i) p) * D (f i) := by
  rw [chain l (fun t=>by rw [constant,c]),slope,Fintype.sum_option]
  simp only [Function.comp_apply,date,coord]

end
end Three.ExitPrimitive

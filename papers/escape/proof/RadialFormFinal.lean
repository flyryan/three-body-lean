import RadialFormBody

/-! Transport the expression from a late real ray to a field of germs. -/
namespace Three.RadialForm
noncomputable section
open MvPolynomial LineValue
variable {K E F : Type} [Field K] [Field E] [Field F] {k : ℝ →+* K} {i : ℝ →+* E}
  {P : LineValue.Point K E} {T r : E} {a b : K}

open ExitGerm

lemma pointwise (x y : ℝ → ℝ) (p : Expr) :
    read ExitGerm.k (put x) (put y) p =
      put (fun t => read (RingHom.id ℝ) (x t) (y t) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [read_C,RingHom.id_apply]; rfl
  | add p q v w => simp only [map_add,v,w];rfl
  | mul_X p j v =>
      simp only [map_mul,v,read_X]
      fin_cases j <;> rfl

lemma germ (x y z : ℝ → ℝ) (A B D : ℝ) (p : Expr) :
    body ExitGerm.k (put x) (put z) (put y) (ExitGerm.k A) (ExitGerm.k B) (ExitGerm.k D) p =
      put (fun t => body (RingHom.id ℝ) (x t) (z t) (y t) A B D p) := by
  simp only [body,pointwise,div_eq_mul_inv,pow_succ,pow_zero]
  rfl
end
end Three.RadialForm

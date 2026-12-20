import TransverseFinal

/-! Evaluation at a constant slope commutes with differentiation. -/
namespace Three.Primitive
noncomputable section
open ZPlane ZPlane.Body Charted Divisor Parity Polynomial
variable {K k : Type*} [Field K] [Field k] [CharZero K] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D : K → K} {F : K[X] → K[X]}
    {G H : K[X]} {x y z u : K} {i j : Fin 3} {σ : Fin 3 → K →+* K}
variable (M : P.Model ι.range)
include M
variable (l : P.Ray z D) (b : ∀ v∈ι.range, D v=0)
include l b


lemma evaluate (f : P.Flow ι.range F) (g : K[X]) :
    D (g.eval z)=(F g).eval z := by
  let φ := evalRingHom z
  have ev (p) : φ p=eval z p := rfl
  have a : Rule φ (D ∘ φ) := l.law.pre φ
  have c : Rule φ (φ ∘ F) := f.law.post φ
  have sr : (D ∘ φ) ∘ C=(φ ∘ F) ∘ C := by
    apply M.ext (a.pre C) (c.pre C)
    · intro x m
      change D (eval z (C x))=eval z (F (C x))
      rw [eval_C,b _ m,f.base _ m,eval_zero]
    all_goals
      simp only [Function.comp_apply,ev,f.dx,f.dr,f.dy,f.dd,
        eval_mul,eval_sub,eval_add,eval_neg,eval_C,eval_X,l.dx,l.dr,l.dy,l.dd]
      rfl
  let w := a.minus c
  have ca (x : K) : C x∈w.ker := sub_eq_zero.mpr (congrFun sr x)
  have vz : X∈w.ker := by
    change D (eval z X)-eval z (F X)=0
    rw [eval_X,l.dz,f.param,eval_zero,sub_zero]
  have good : g∈w.ker := by
    induction g using Polynomial.induction_on' with
    | add p q hp hq => exact w.ker.add_mem hp hq
    | monomial n t =>
      rw [←C_mul_X_pow_eq_monomial]
      exact w.ker.mul_mem (ca t) (w.ker.pow_mem vz n)
  exact sub_eq_zero.mp good

end
end Three.Primitive

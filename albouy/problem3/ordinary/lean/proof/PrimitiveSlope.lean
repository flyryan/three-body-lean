import PrimitiveEvaluate

/-! An antiderivative in the parameter field specializes at every regular constant slope. -/
namespace Three.Primitive
noncomputable section
open ZPlane ZPlane.Body Charted Divisor Parity Polynomial
variable {K k : Type*} [Field K] [Field k] [CharZero K] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D : K → K} {F : K[X] → K[X]}
    {G H : K[X]} {x y z u : K} {i j : Fin 3} {σ : Fin 3 → K →+* K}


def HasIntegral (P : Body K) (T : Subring K) (x : K) :=
  ∃ (F : K[X] → K[X]) (G H : K[X]), P.Flow T F ∧ G≠0 ∧ F G=0 ∧ F H=C x*G

omit [CharZero K] in
lemma quotient (a : Law D) (n : y≠0) (h : D y=0) (e : D x=u*y) :
    D (x/y)=u := by
  have s := congrArg D (div_mul_cancel₀ x n)
  rw [prodD a,h,e,mul_zero,add_zero] at s
  exact mul_right_cancel₀ n s

variable (M : P.Model ι.range)
include M

lemma specialize (f : P.Flow ι.range F) (g : F G=0) (h : F H=C x*G)
    (l : P.Ray z D) (b : ∀ v∈ι.range, D v=0) (w : G.eval z≠0) :
    ∃ y, D y=x := by
  have a := evaluate M l b f G
  have c := evaluate M l b f H
  rw [g,eval_zero] at a
  rw [h,eval_mul,eval_C] at c
  exact ⟨_,quotient l.law w a c⟩

lemma transverse (w : HasIntegral P ι.range x) (h : Prime p) :
    ∃ z∈ι.range, ∃ D, P.Ray z D ∧ (∀ v∈ι.range, D v=0) ∧
      (∃ a, D (P.table ι p)=P.table ι a ∧ ¬p∣a) ∧ ∃ y, D y=x := by
  obtain ⟨F,G,H,f,n,g,t⟩ := w
  obtain ⟨z,v,r,D,l,b,h⟩ := Transverse.transverse M h n
  exact ⟨z,v,D,l,b,h,specialize M f g t l b r⟩

end
end Three.Primitive

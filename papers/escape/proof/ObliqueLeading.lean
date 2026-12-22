import ObliqueNormalize

/-! The three coefficient equations used by the sign test. -/
namespace Three.Oblique
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {E : Type*} [Field E] (Q : Body E) (q : Coordinates E) (w : E)


structure Leading (Q : Body E) (q : Coordinates E) (w a e n g y k : E) : Prop where
  fixed : q.stream g=0
  next : q.t^2*q.stream y+w*q.t*q.pd g=e*q.t^2*g
  third : q.t^2*q.stream k+w*q.t*q.pd y=
    n*Q.rate q*g-Q.lower q g+a*g+e*q.t^2*y

variable {p : E[X]} {a e : E} (eq : motion Q q w p=(C a+C e*(C (q.t^2)*X))*p)
include eq

lemma relations (j : ℕ) :
    q.t^2*q.stream (p.coeff j)+w*q.t*q.pd (p.coeff (j+1))=
    ((j:E)+2)*Q.rate q*(p.coeff (j+2))-Q.lower q (p.coeff (j+2))+
      a*(p.coeff (j+2))+e*q.t^2*p.coeff (j+1) := by
  have k := coefficient Q q w p j
  rw [eq,add_mul,coeff_add,coeff_C_mul,mul_assoc (C e),coeff_C_mul,
    mul_assoc (C (q.t^2)),coeff_C_mul,coeff_X_mul] at k
  linear_combination -k

theorem leading (nt : q.t≠0) {j : ℕ} (n : p.natDegree=j+2) :
    Leading Q q w a e (j+2) (p.coeff (j+2)) (p.coeff (j+1)) (p.coeff j) := by
  have u := relations Q q w eq (j+1)
  have v := relations Q q w eq (j+2)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+1+2),(Q.lowerLaw q).zero] at u
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+2+2),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+2+1),(Q.lowerLaw q).zero,
    show q.pd 0=0 from (q.deriv 1).zero] at v
  refine ⟨?_,?_,relations Q q w eq j⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 nt)
    linear_combination v
  · linear_combination u

end
end Three.Oblique

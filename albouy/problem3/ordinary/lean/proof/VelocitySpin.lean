import VelocityReverse

/-! The scaled vector field on the polynomial in the radial
velocity parameter. There is no Laurent series assumption. -/
namespace Three.ZPlane.Body
noncomputable section
open Polynomial
variable {E : Type*} [Field E] (Q : Body E) (q : Coordinates E)

def spin (p : E[X]) :=
  C (q.t^2)*X^2*byCoeff q.law p + byCoeff (Q.lowerLaw q) p -
    C (Q.rate q)*X*derivative p

lemma spinLaw : Law (Q.spin q) :=
  (((byCoeff_law q.law).scale (C (q.t^2)*X^2)).plus
    (byCoeff_law (Q.lowerLaw q))).minus (var_law.scale (C (Q.rate q)*X))

lemma spin_C (x : E) :
    Q.spin q (C x)=C (q.t^2)*X^2*C (q.stream x)+C (Q.lower q x) := by
  rw [spin,byCoeff_C,byCoeff_C,derivative_C,mul_zero,sub_zero]
lemma spin_X : Q.spin q X= -(C (Q.rate q)*X) := by
  rw [spin,byCoeff_X,byCoeff_X,derivative_X,mul_zero,zero_add,mul_one,zero_sub]

lemma spin_coeff (p : E[X]) (i) :
    (Q.spin q p).coeff (i+2)=q.t^2*q.stream (p.coeff i)+Q.lower q (p.coeff (i+2))-
      (i+2:E)*Q.rate q*p.coeff (i+2) := by
  rw [spin,coeff_sub,coeff_add,mul_assoc,mul_assoc,coeff_C_mul,coeff_C_mul,
    mul_comm (X^2),coeff_mul_X_pow,coeff_X_mul,coeff_derivative,byCoeff_at,byCoeff_at,Nat.cast_succ]
  ring

lemma spin_degree (p : E[X]) : (Q.spin q p).natDegree≤p.natDegree+2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  rintro (_|_|i) h
  · omega
  · omega
  rw [spin_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i+2),q.law.zero,
    (Q.lowerLaw q).zero]
  ring

lemma top_coeff (p : E[X]) :
    (Q.spin q p).coeff (p.natDegree+2)=q.t^2*q.stream p.leadingCoeff := by
  rw [spin_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < p.natDegree+2),
    coeff_natDegree,(Q.lowerLaw q).zero]
  ring

lemma top_mult {p f : E[X]} (n : p≠0) (e : Q.spin q p=f*p) :
    f.natDegree≤2 ∧ q.t^2*q.stream p.leadingCoeff=f.coeff 2*p.leadingCoeff := by
  have d : f.natDegree≤2 := by
    by_cases h : f=0
    · simp [h]
    have v := Q.spin_degree q p
    rw [e,natDegree_mul h n] at v
    omega
  refine ⟨d,?_⟩
  rw [←Q.top_coeff q p,e,mul_comm f]
  exact coeff_mul_add_eq_of_natDegree_le le_rfl d |>.trans (by rw [coeff_natDegree,mul_comm])

end
end Three.ZPlane.Body

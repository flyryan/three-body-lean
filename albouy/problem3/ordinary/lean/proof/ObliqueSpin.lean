import PrimitiveFinal

/-! The polynomial vector field in the slope and radial parameter, including angular momentum. -/
namespace Three.Oblique
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {E : Type*} [Field E] (Q : Body E) (q : Coordinates E) (w : E)


def motion (p : E[X]) := Q.spin q p+C (w*q.t)*X*byCoeff (q.deriv 1) p

lemma law : Law (motion Q q w) :=
  (Q.spinLaw q).plus ((byCoeff_law (q.deriv 1)).scale (C (w*q.t)*X))

lemma constant (x : E) :
    motion Q q w (C x)=C (q.t^2)*X^2*C (q.stream x)+C (Q.lower q x)+
      C (w*q.t)*X*C (q.pd x) := by
  rw [motion,spin_C,byCoeff_C]

lemma variable_rate : motion Q q w X= -(C (Q.rate q)*X) := by
  rw [motion,spin_X,byCoeff_X,mul_zero,add_zero]

lemma coefficient (p : E[X]) (i) :
    (motion Q q w p).coeff (i+2)=q.t^2*q.stream (p.coeff i)+Q.lower q (p.coeff (i+2))-
      (i+2:E)*Q.rate q*p.coeff (i+2)+w*q.t*q.pd (p.coeff (i+1)) := by
  rw [motion,coeff_add,spin_coeff,mul_assoc (C (w*q.t)),coeff_C_mul,coeff_X_mul,byCoeff_at]

lemma degree (p : E[X]) : (motion Q q w p).natDegree≤p.natDegree+2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  rintro (_|_|i) h
  · omega
  · omega
  rw [coefficient,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i+1),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i+2),q.law.zero,
    (Q.lowerLaw q).zero,show q.pd 0=0 from (q.deriv 1).zero]
  ring

lemma top (p : E[X]) :
    (motion Q q w p).coeff (p.natDegree+2)=q.t^2*q.stream p.leadingCoeff := by
  rw [coefficient,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < p.natDegree+2),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < p.natDegree+1),
    coeff_natDegree,(Q.lowerLaw q).zero,show q.pd 0=0 from (q.deriv 1).zero]
  ring

lemma top_mult {p f : E[X]} (n : p≠0) (e : motion Q q w p=f*p) :
    f.natDegree≤2 ∧ q.t^2*q.stream p.leadingCoeff=f.coeff 2*p.leadingCoeff := by
  have d : f.natDegree≤2 := by
    by_cases h : f=0
    · simp [h]
    have v := degree Q q w p
    rw [e,natDegree_mul h n] at v
    omega
  refine ⟨d,?_⟩
  rw [←top Q q w p,e,mul_comm f]
  exact coeff_mul_add_eq_of_natDegree_le le_rfl d |>.trans (by rw [coeff_natDegree,mul_comm])

end
end Three.Oblique

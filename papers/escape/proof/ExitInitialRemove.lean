import ExitInitialLift

/-! Remove precisely the common power of the parameter. -/
namespace Three.ExitInitial
noncomputable section
open Polynomial ExitPartial ExitRank Filter Topology 
variable {a b c L Y : Edge → ℝ} {s e t r x : ℝ} {f : MvPolynomial Edge ℝ} {F B : Polynomial Form} {d n : ℕ}


lemma strip (h : F≠0) : ∃ n : ℕ, ∃ B : Polynomial Form, F=X^n*B ∧ B.coeff 0≠0 := by
  classical
  have ex : ∃ i : ℕ, ∃ n : ℕ, ∃ B : Polynomial Form, F=X^n*B ∧ B.natDegree=i :=
    ⟨F.natDegree,0,F,by simp,rfl⟩
  obtain ⟨n,B,u,v⟩:=Nat.find_spec ex
  refine ⟨n,B,u,fun z=>?_⟩
  obtain ⟨Q,w⟩:=X_dvd_iff.mpr z
  have q : Q≠0:=by
    intro k
    simp [u,w,k] at h
  have er : F=X^(n+1)*Q:=by rw [u,w,pow_succ,mul_assoc]
  have t : Nat.find ex ≤ Q.natDegree:=Nat.find_min' ex ⟨n+1,Q,er,rfl⟩
  rw [w,natDegree_mul X_ne_zero q,natDegree_X] at v
  omega

lemma test_zero (s : ℝ) (L : Edge→ℝ) (F : Polynomial Form) :
    test s L 0 F = value (RingHom.id ℝ) s L (F.coeff 0) := by
  induction F using Polynomial.induction_on' with
  | add f g p q => rw [map_add,p,q,coeff_add,map_add]
  | monomial n r =>
    cases n with
    | zero => rw [←C_mul_X_pow_eq_monomial,pow_zero,mul_one,scalar,coeff_C_zero]
    | succ n =>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,var,zero_pow (Nat.succ_ne_zero n),mul_zero,
        pow_succ,←mul_assoc,coeff_mul_X_zero,map_zero]

end
end Three.ExitInitial

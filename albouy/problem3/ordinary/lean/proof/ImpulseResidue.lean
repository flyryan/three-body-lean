import ImpulseDatum

/-! A double denominator detects all three variations on its own edge. -/
namespace Three.Impulse
noncomputable section
open Polynomial
variable {p q r : Datum} {a b c : Variation}

theorem distinct.symm (h : distinct p q) : distinct q p :=
  h.imp Ne.symm Ne.symm

theorem apart (h : distinct p q) : ¬ N p ∣ N q := by
  intro hd
  have eq := eq_of_monic_of_dvd_of_natDegree_le (monic_N p) (monic_N q) hd
    (by rw [degree_N, degree_N])
  have e0 := congrArg (eval (0 : ℝ)) eq
  have e1 := congrArg (eval (1 : ℝ)) eq
  simp only [eval_N, base] at e0 e1
  have hd' : p.d = q.d := by linarith
  rw [hd'] at e0
  exact h.elim (fun f => f hd') (fun f => f (by linarith))

theorem degree_D (p : Datum) : (D p).natDegree ≤ 1 := by
  unfold D
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_add_C, natDegree_C]

theorem degree_L (p : Datum) (a : Variation) : (L p a).natDegree ≤ 1 := by
  refine natDegree_add_le_of_degree_le ?_ (by simp)
  simpa using natDegree_mul_le_of_le (degree_D p) (le_refl (C a.d).natDegree)

theorem linear_zero {f : ℝ[X]} (hf : f.natDegree ≤ 1) (hd : N p ∣ f) : f = 0 := by
  by_contra hn
  have h := natDegree_le_of_dvd hd hn
  rw [degree_N] at h
  omega

theorem not_w (p : Datum) : ¬N p ∣ C p.w := by
  intro hd
  have he := linear_zero (by simp) hd
  exact p.wi.ne' (by simpa using congrArg (eval (0 : ℝ)) he)

theorem not_D (p : Datum) : ¬N p ∣ D p := by
  intro hd
  have he := congrArg (eval (1-p.d)) (linear_zero (degree_D _) hd)
  rw [eval_D, eval_zero] at he
  linarith

theorem not_weighted (p : Datum) : ¬N p ∣ C p.w * D p := by
  intro hd
  exact ((prime_N p).dvd_or_dvd hd).elim (not_w p) (not_D p)

theorem shape (hd : N p ∣ M p a) : a.d = 0 ∧ a.h = 0 := by
  have h : N p ∣ C p.w * D p * L p a := by
    unfold M at hd
    exact (dvd_sub_right (dvd_mul_left _ _)).mp hd
  have e := linear_zero (degree_L p a)
    (((prime_N p).dvd_or_dvd h).resolve_left (not_weighted p))
  have e0 := congrArg (eval (-p.d)) e
  have e1 := congrArg (eval (1-p.d)) e
  simp only [L, eval_add, eval_mul, eval_C, eval_D, eval_zero] at e0 e1
  constructor <;> linarith

theorem strip {f : ℝ[X]} (h : distinct p q) (k : distinct p r)
    (hd : N p ∣ f * N q ^ 2 * N r ^ 2) : N p ∣ f := by
  have t := prime_N p
  exact (t.dvd_or_dvd ((t.dvd_or_dvd hd).resolve_right
    (fun e => apart k (t.dvd_of_dvd_pow e)))).resolve_right
      (fun e => apart h (t.dvd_of_dvd_pow e))

theorem residue (h : distinct p q) (k : distinct p r)
    (hd : N p ^ 2 ∣ M p a * N q ^ 2 * N r ^ 2) :
    a.d = 0 ∧ a.h = 0 ∧ a.w = 0 := by
  have hm : N p ∣ M p a := strip h k ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
  obtain ⟨ed, eh⟩ := shape hm
  refine ⟨ed, eh, ?_⟩
  have eq : M p a = C a.w * D p * N p := by simp [M, L, ed, eh]
  have hh : N p * N p ∣ N p * (C a.w * D p * N q ^ 2 * N r ^ 2) := by
    rw [sq, eq] at hd
    convert hd using 1
    ring
  have hh' := (mul_dvd_mul_iff_left (prime_N p).ne_zero).mp hh
  have hh'' := ((prime_N p).dvd_or_dvd (strip h k hh')).resolve_right (not_D p)
  have he := linear_zero (by simp) hh''
  simpa using congrArg (eval (0 : ℝ)) he

end
end Three.Impulse

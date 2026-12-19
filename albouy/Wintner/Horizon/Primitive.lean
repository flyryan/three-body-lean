module

public import Horizon.Tail
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

variable {n k : ℕ} {p q : ℝ[X]}

/-- Invert the triangular operator on polynomials. -/
lemma invert_op (k : ℝ) (hk : k≠0) (p : ℝ[X]) :
    ∃ q : ℝ[X], q.natDegree ≤ p.natDegree ∧ derivative q - C k*q = p := by
  have l : C k * C k⁻¹ = (1:ℝ[X]) := by rw [←C_mul,mul_inv_cancel₀ hk,C_1]
  suffices ∃ r : ℝ[X], r.natDegree ≤ p.natDegree ∧
      derivative r - C k*r = derivative p by
    obtain ⟨r,d,h⟩ := this
    refine ⟨C k⁻¹*(r-p),?_,?_⟩
    · exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]
                                       exact (natDegree_sub_le _ _).trans (max_le d le_rfl))
    rw [derivative_mul,derivative_C,zero_mul,zero_add,map_sub,sub_eq_iff_eq_add.mp h,
      add_sub_cancel_left,←mul_assoc,mul_comm (C k⁻¹) (C k),l,one_mul,←mul_assoc,l,one_mul]
    ring
  by_cases e : p.natDegree=0
  · have u : derivative p=0 := by rw [eq_C_of_natDegree_le_zero e.le,derivative_C]
    exact ⟨0,by simp,by simp [u]⟩
  have d := natDegree_derivative_lt e
  obtain ⟨r,w,y⟩ := invert_op k hk (derivative p)
  exact ⟨r,w.trans d.le,y⟩
termination_by p.natDegree

def primitive (k : ℕ) (p : ℝ[X]) : ℝ[X] :=
  if h : k=0 then 0 else (invert_op k (by exact_mod_cast h) p).choose

lemma primitive_degree (k : ℕ) (p : ℝ[X]) : (primitive k p).natDegree ≤ p.natDegree := by
  unfold primitive
  split
  · simp
  · rename_i h
    exact (invert_op k (by exact_mod_cast h) p).choose_spec.1

lemma primitive_eq (k : ℕ) (e : 0<k) (p : ℝ[X]) :
    derivative (primitive k p) - C (k:ℝ)*(primitive k p)=p := by
  rw [primitive,dite_eq_right e.ne']
  exact (invert_op k (by exact_mod_cast e.ne') p).choose_spec.2

lemma differentiate {t : ℝ} (ht : 0<t) (k : ℕ) (p : ℝ[X]) :
    HasDerivAt (fun x => p.eval (Real.log x) / x^k)
      ((derivative p-C (k:ℝ)*p).eval (Real.log t) / t^k / t) t := by
  have h := ((p.hasDerivAt _).comp t (Real.hasDerivAt_log ht.ne')).div
    ((hasDerivAt_id' t).pow k) (pow_ne_zero _ ht.ne')
  convert h using 1
  · rfl
  simp only [Pi.pow_apply,Function.comp_apply]
  rw [eval_sub,eval_mul,eval_C]
  cases k <;> simp only [Nat.succ_sub_one,Nat.cast_succ,Nat.cast_zero,zero_mul,
    sub_zero,pow_zero,pow_succ]
  all_goals field_simp
  ring

lemma differentiate_cut {p q : Deck} {t : ℝ} (ht : 0<t)
    (h : ∀ i ≤ n, derivative (q i) - C (i:ℝ)*q i=p i) :
    HasDerivAt (cut q n) (cut p n t / t) t := by
  unfold cut
  simp only [div_eq_mul_inv,Finset.sum_mul]
  refine HasDerivAt.fun_sum ?_
  intro i hi
  simpa only [h _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),div_eq_mul_inv] using
    differentiate ht i (q i)

end Horizon

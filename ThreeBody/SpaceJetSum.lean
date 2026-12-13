module

public import ThreeBody.SpaceJet

/-! # Finite sums, products and truncated inputs -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Polynomial
variable {n m : ℕ} {ι : Type*}

lemma Fits.sum {f : ι → ℂ → ℂ} {p : ι → ℂ[X]} {s : Finset ι}
    (h : ∀ i ∈ s, Fits n (f i) (p i)) :
    Fits n (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Fits.constant n 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

lemma Fits.prod {f : ι → ℂ → ℂ} {p : ι → ℂ[X]} {s : Finset ι}
    (h : ∀ i ∈ s, Fits n (f i) (p i)) :
    Fits n (fun z => ∏ i ∈ s, f i z) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Fits.constant n 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

lemma Fits.power (n k : ℕ) : Fits n (fun z => z^k) (Polynomial.X ^ k) := by
  refine ⟨analyticAt_id.fun_pow k, ?_⟩
  intro m _
  rw [discCoeff,iteratedDeriv_fun_pow_zero,coeff_X_pow]
  split
  · subst k
    simp [smul_eq_mul,Nat.factorial_ne_zero]
  · simp

def prefixPoly (a : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n+1), C (a k) * Polynomial.X^k

lemma prefixPoly_coeff (a : ℕ → ℂ) (hm : m ≤ n) : (prefixPoly a n).coeff m = a m := by
  simp only [prefixPoly,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_range_succ_iff.mpr hm)]

lemma prefixPoly_degree (a : ℕ → ℂ) (n : ℕ) : (prefixPoly a n).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).trans_le
    (Finset.mem_range_succ_iff.mp hi))

lemma prefixPoly_eval (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    (prefixPoly a n).eval z = ∑ k ∈ Finset.range (n+1), z^k * a k := by
  simp only [prefixPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma Fits.prefix {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : AnalyticAt ℂ f 0) (ha : ∀ m ≤ n, discCoeff f m = a m) :
    Fits n f (prefixPoly a n) :=
  ⟨hf,fun m hm => (ha m hm).trans (prefixPoly_coeff a hm).symm⟩

end ThreeBody.Space

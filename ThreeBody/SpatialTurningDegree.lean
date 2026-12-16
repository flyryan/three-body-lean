module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Total degree in the two hidden mass parameters -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

/-- A nonzero monomial in the two variables has total degree at most `n`. -/
def Grade (f : ℝ[X][X]) (n : ℕ) : Prop :=
  ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ n

namespace Grade

variable {f g : ℝ[X][X]} {m n : ℕ}

lemma le (h : Grade f m) (hm : m ≤ n) : Grade f n :=
  fun i hi => (h i hi).trans hm

lemma coeff (h : Grade f m) {i : ℕ} (hi : i ≤ m) :
    (f.coeff i).natDegree + i ≤ m := by
  by_cases hz : f.coeff i = 0
  · simpa [hz] using hi
  exact h i hz

lemma mono_degree (h : Grade f m) : f.natDegree ≤ m := by
  by_cases hf : f = 0
  · simp [hf]
  exact (Nat.le_add_left _ _).trans (h _ (leadingCoeff_ne_zero.mpr hf))

lemma add (hf : Grade f m) (hg : Grade g n) : Grade (f+g) (max m n) := by
  intro i hi
  rw [coeff_add] at *
  have h : i ≤ max m n := by
    by_contra! e
    exact hi (by rw [coeff_eq_zero_of_natDegree_lt
      (show f.natDegree < i from lt_of_le_of_lt (hf.mono_degree.trans (le_max_left _ _)) e),
      coeff_eq_zero_of_natDegree_lt
      (show g.natDegree < i from lt_of_le_of_lt (hg.mono_degree.trans (le_max_right _ _)) e), add_zero])
  have ha := (hf.le (le_max_left m n)).coeff h
  have hb := (hg.le (le_max_right m n)).coeff h
  have hd := natDegree_add_le (f.coeff i) (g.coeff i)
  omega

lemma neg (hf : Grade f m) : Grade (-f) m := by
  intro i hi
  rw [coeff_neg, natDegree_neg]
  exact hf i (by simpa using hi)

lemma sub (hf : Grade f m) (hg : Grade g n) : Grade (f-g) (max m n) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma mul (hf : Grade f m) (hg : Grade g n) : Grade (f*g) (m+n) := by
  intro i hi
  rw [coeff_mul] at *
  have term {a b : ℕ} (hh : a+b=i) (hn : f.coeff a * g.coeff b ≠ 0) :
      (f.coeff a * g.coeff b).natDegree + i ≤ m+n := by
    have ha := hf a (left_ne_zero_of_mul hn)
    have hb := hg b (right_ne_zero_of_mul hn)
    have hd := natDegree_mul_le (p:=f.coeff a) (q:=g.coeff b)
    omega
  have h : i ≤ m+n := by
    obtain ⟨⟨a,b⟩,he,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact (Nat.le_add_left _ _).trans (term (Finset.mem_antidiagonal.mp he) hn)
  apply Nat.le_sub_iff_add_le h |>.mp
  refine natDegree_sum_le_of_forall_le _ _ ?_
  rintro ⟨a,b⟩ he
  by_cases hn : f.coeff a * g.coeff b = 0
  · simp [hn]
  exact (Nat.le_sub_iff_add_le h).mpr (term (Finset.mem_antidiagonal.mp he) hn)

lemma const (p : ℝ[X]) : Grade (C p) p.natDegree := by
  intro i hi
  by_cases he : i = 0
  · simp [he]
  simp [coeff_C, he] at hi

lemma X_right : Grade X 1 := by
  intro i hi
  by_cases he : i = 1
  · simp [he]
  simp [coeff_X, Ne.symm he] at hi

lemma X_left : Grade (C X) 1 := by simpa using const X

lemma scalar (a : ℝ) : Grade (C (C a)) 0 := by simpa using const (C a)

lemma numeral (n : ℕ) [n.AtLeastTwo] : Grade (ofNat(n)) 0 := by
  change Grade (n : ℝ[X][X]) 0
  simpa only [map_natCast] using scalar (n : ℝ)

lemma one : Grade 1 0 := by simpa using scalar 1

lemma pow (hf : Grade f m) (k : ℕ) : Grade (f^k) (m*k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hf

end Grade

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact

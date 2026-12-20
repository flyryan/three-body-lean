module

public import EqualStep.Series

@[expose] public section
namespace EqualStep.Pack
open Finset

/-! Recover every coefficient of an integer-valued sum by a single evaluation
at a radix larger than its total absolute weight. The same exponent may appear
many times, with either sign. -/
variable {ι : Type} [Fintype ι] (B : ℤ) (a : ι→ℤ) (k : ι→ℕ)

def bucket (n : ℕ) := ∑ i, if k i=n then a i else 0
def carry (n : ℕ) := ∑ i, if n ≤ k i then a i * B^(k i-n) else 0

lemma split (n : ℕ) :
    carry B a k n = bucket a k n + carry B a k (n+1)*B := by
  unfold carry bucket
  rw [sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy (k i) n with h|h|h
  · simp [h.ne,not_le.mpr h,not_le.mpr (lt_trans h (Nat.lt_succ_self n))]
  · simp [h]
  · rw [ite_eq_left h.le,ite_eq_right h.ne',ite_eq_left (show n+1≤k i from h),zero_add,show k i-n=k i-(n+1)+1 by omega,
      pow_succ,mul_assoc]

lemma budget (n : ℕ) : |bucket a k n| ≤ ∑ i, |a i| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  split <;> simp

lemma separate (h : ∑ i, |a i| < B) (e : ∑ i, a i*B^(k i)=0) :
    ∀ n, bucket a k n=0 := by
  have pos : 0<B := lt_of_le_of_lt (sum_nonneg (fun _ _ => abs_nonneg _)) h
  have step (n : ℕ) (y : carry B a k n=0) :
      bucket a k n=0 ∧ carry B a k (n+1)=0 := by
    rw [split] at y
    have t : B ∣ bucket a k n := ⟨-carry B a k (n+1),by linear_combination y⟩
    have b := Int.eq_zero_of_abs_lt_dvd t ((budget a k n).trans_lt h)
    rw [b,zero_add] at y
    exact ⟨b,(mul_eq_zero.mp y).resolve_right pos.ne'⟩
  have all (n : ℕ) : carry B a k n=0 := by
    induction n with
    | zero => simpa [carry] using e
    | succ n ih => exact (step n ih).2
  exact fun n => (step n (all n)).1

lemma transfer (h : ∑ i, |a i| < B) (e : ∑ i, a i*B^(k i)=0) (v : ℕ→ℝ) :
    ∑ i, (a i:ℝ)*v (k i)=0 := by
  have z:=separate B a k h e
  have w : ∀ i ∈ univ, k i ∈ univ.image k := fun i h => mem_image_of_mem k h
  rw [←sum_fiberwise_of_maps_to w]
  refine sum_eq_zero fun n _ => ?_
  have j : ∑ i ∈ univ with k i=n,(a i:ℝ)=0 := by
    rw [←Int.cast_sum,sum_filter]
    change (bucket a k n:ℝ)=0
    rw [z,Int.cast_zero]
  rw [← zero_mul (v n),← j,sum_mul]
  exact sum_congr rfl fun i h => by rw [(mem_filter.mp h).2]

end EqualStep.Pack

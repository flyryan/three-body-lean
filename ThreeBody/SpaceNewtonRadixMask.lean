module

public import ThreeBody.SpaceNewtonRadixDigits

/-! # Simultaneous extraction of alternate blocks of coefficients. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Radix
open Ribbon Finset
variable {p n m a b i j l w k : ℕ} {f g : ℕ → ℕ}

lemma low_digit (hi : i < k) :
    digit p (a+(2^p)^k*b) i = digit p a i := by
  have h : (2^p)^(i+1) ∣ (2^p)^k := Nat.pow_dvd_pow _ hi
  obtain ⟨r,hr⟩ := h
  rw [digit,digit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
    hr,pow_succ,mul_assoc, Nat.add_mul_mod_self_left]

lemma high_digit (ha : a < (2^p)^k) (b i : ℕ) :
    digit p (a+(2^p)^k*b) (k+i) = digit p b i := by
  rw [digit,pow_add,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ha,zero_add,digit]

lemma full_digit (p : ℕ) (hi : i < k) :
    digit p ((2^p)^k-1) i = 2^p-1 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have h : (2^p:ℕ)^(k+1)-1 = (2^p-1)+2^p*((2^p)^k-1) := by
      have h0 : (0:ℕ) < (2^p)^k := by positivity
      rw [pow_succ',Nat.mul_sub_left_distrib,mul_one]
      have h1 := Nat.mul_le_mul_left (2^p) (show 1 ≤ (2^p)^k from h0)
      rw [mul_one] at h1
      have h2 : 0 < (2:ℕ)^p := by positivity
      omega
    rw [h]
    have he : (2^p:ℕ)-1 < 2^p := Nat.sub_lt (by positivity) (by decide)
    cases i with
    | zero => rw [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he]
    | succ i =>
      rw [digit_succ,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt he,zero_add]
      exact ih (by omega)

/-- Blocks of k zero digits followed by k all-one digits, repeated 2^m times. -/
def stripe (p k : ℕ) : ℕ → ℕ
  | 0 => (((1:ℕ) <<< (p*k))-1) <<< (p*k)
  | m+1 =>
    let w := stripe p k m
    w + (w <<< (p*(2*k*2^m)))

lemma stripe_zero (p k : ℕ) : stripe p k 0 = (2^p)^k*((2^p)^k-1) := by
  simp only [stripe,Nat.shiftLeft_eq,one_mul,pow_mul,mul_comm ((2^p:ℕ)^k)]

lemma stripe_succ (p k m : ℕ) :
    stripe p k (m+1) = stripe p k m + (2^p)^(2*k*2^m) * stripe p k m := by
  simp only [stripe,Nat.shiftLeft_eq]
  rw [mul_comm (stripe p k m), pow_mul]

lemma stripe_size (p k m : ℕ) : stripe p k m < (2^p)^(2*k*2^m) := by
  induction m with
  | zero =>
    rw [stripe_zero,pow_zero,mul_one,two_mul,pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by positivity) (by decide)) (by positivity)
  | succ m ih =>
    rw [stripe_succ,pow_succ,←mul_assoc,mul_two,pow_add]
    have h := Nat.mul_le_mul_left ((2^p)^(2*k*2^m)) ih
    rw [Nat.mul_succ] at h
    omega

lemma stripe_digit (p : ℕ) (hi : i < 2*k*2^m) :
    digit p (stripe p k m) i = if i % (2*k) < k then 0 else 2^p-1 := by
  induction m generalizing i with
  | zero =>
    simp only [pow_zero,mul_one] at hi
    rw [stripe_zero,Nat.mod_eq_of_lt hi]
    split
    next h =>
      simpa [digit] using low_digit (p:=p) (a:=0) (b:=(2^p)^k-1) h
    next h =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [←zero_add ((2^p)^k*((2^p)^k-1)),high_digit (by positivity)]
      exact full_digit p (by omega)
  | succ m ih =>
    rw [stripe_succ]
    by_cases h : i < 2*k*2^m
    · rw [low_digit h,ih h]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [pow_succ,←mul_assoc,mul_two] at hi
    rw [high_digit (stripe_size p k m),ih (by omega)]
    rw [add_comm (2*k*2^m),Nat.add_mul_mod_self_left]

end Radix

end Newton

end ThreeBody.Space

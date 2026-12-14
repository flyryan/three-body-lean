module

public import ThreeBody.SpaceNewtonRadixMask

/-! # Multiplication of every digit by its position, with logarithmic depth. -/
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

def weighted (p l w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    weighted p l w k + ((w &&& stripe p (2^k) (l-(k+1))) <<< k)

def euler (p l w : ℕ) := weighted p l w l

lemma lower_bit (i k : ℕ) :
    i % 2^(k+1) = i % 2^k + (if i % (2*2^k) < 2^k then 0 else 2^k) := by
  rw [pow_succ']
  have h := Nat.mod_lt i (show 0 < 2*2^k by positivity)
  have e := Nat.mod_mul_left_mod i 2 (2^k)
  split
  next ha => rw [Nat.mod_eq_of_lt ha] at e; simpa using e
  next ha =>
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
    omega

lemma stripe_part (hw : w < (2^p)^n) (hn : n ≤ 2^l) (hk : k < l) :
    (w &&& stripe p (2^k) (l-(k+1))) =
    encode p n (fun i => if i % (2*2^k) < 2^k then 0 else digit p w i) := by
  have hz : 2*2^k*2^(l-(k+1)) = (2:ℕ)^l := by
    rw [←pow_succ',←pow_add,Nat.add_sub_of_le hk]
  have hle := (Nat.and_le_left (n:=w) (m:=stripe p (2^k) (l-(k+1)))).trans_lt hw
  refine (encode_digit hle).symm.trans ?_
  apply sum_congr rfl
  intro i hi
  have hu : i < 2*2^k*2^(l-(k+1)) := by
    rw [hz]; exact (mem_range.mp hi).trans_le hn
  dsimp only
  rw [digit_and,stripe_digit _ hu]
  split
  · simp
  · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (digit_lt p w i)]

lemma weighted_ok (hw : w < (2^p)^n) (hn : n ≤ 2^l) (hk : k ≤ l) :
    weighted p l w k = encode p n (fun i => (i%2^k)*digit p w i) := by
  induction k with
  | zero => simp [weighted,encode,Nat.mod_one]
  | succ k ih =>
    rw [weighted,ih (by omega),Nat.shiftLeft_eq,stripe_part hw hn hk,
      mul_comm (encode _ _ _),←encode_scale,←encode_add]
    apply sum_congr rfl
    intro i _
    dsimp only
    rw [lower_bit]
    split <;> ring

lemma euler_ok (hw : w < (2^p)^n) (hn : n ≤ 2^l) :
    euler p l w = encode p n (fun i => i*digit p w i) := by
  rw [euler,weighted_ok hw hn le_rfl]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hn)]

lemma euler_encode (hf : ∀ j < n, f j < 2^p) (hn : n ≤ 2^l) :
    euler p l (encode p n f) = encode p n (fun i => i*f i) := by
  rw [euler_ok (encode_lt hf) hn]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [digit_encode hf (mem_range.mp hi)]

end Radix

end Newton

end ThreeBody.Space

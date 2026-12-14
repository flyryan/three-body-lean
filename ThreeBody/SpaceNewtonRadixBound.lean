module

public import ThreeBody.SpaceNewtonRadixEuler

/-! # One mask test controls all unsigned digits and their sum. -/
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

lemma repeated (hp : 0 < p) (n a : ℕ) : a * ones p n = encode p n (fun _ => a) := by
  induction n with
  | zero => simp [ones,encode]
  | succ n ih =>
    rw [ones_succ hp,encode_succ,← ih]
    ring

lemma masked_digits (hp : 0 < p) (ha : a < 2^p)
    (hm : (w &&& (a * ones p n)) = w) :
    w < (2^p)^n ∧ ∀ i < n, digit p w i ≤ a := by
  rw [repeated hp] at hm
  have h (i : ℕ) (_ : i < n) : (fun _ => a) i < 2^p := ha
  constructor
  · exact (show w ≤ encode p n (fun _ => a) by
      exact hm ▸ (Nat.and_le_right (n:=w) (m:=encode p n (fun _ => a)))).trans_lt (encode_lt h)
  · intro i hi
    have hh := (congrArg (fun z => digit p z i) hm).symm
    rw [digit_and,digit_encode h hi] at hh
    exact hh.le.trans Nat.and_le_right

def total (p w : ℕ) := w % ((1 <<< p) - 1)

lemma total_encode (hp : 0 < p) (hf : ∀ i < n, f i ≤ a) (hs : n*a+1 < 2^p) :
    total p (encode p n f) = ∑ i ∈ range n, f i := by
  have hb : ∑ i ∈ range n, f i ≤ n*a := by
    simpa using sum_le_sum (s:=range n) (g:=fun _ => a)
      (fun i hi => hf i (mem_range.mp hi))
  rw [total,Nat.shiftLeft_eq,one_mul]
  exact encode_mod hp (by omega)

def lower (f : ℕ → ℕ) (i : ℕ) := (i+1)*f (i+1)
def diff (p l w : ℕ) := euler p l w >>> p

lemma diff_ok (hf : ∀ j < n, f j < 2^p) (hn : n ≤ 2^l) :
    diff p l (encode p n f) = encode p (n-1) (lower f) := by
  rw [diff,euler_encode hf hn,Nat.shiftRight_eq_div_pow]
  cases n with
  | zero => simp [encode]
  | succ n =>
    rw [encode_succ,zero_mul,zero_add,Nat.mul_div_cancel_left _ (by positivity)]
    rfl

lemma lower_bound (hf : ∀ i < n, f i ≤ a) : ∀ i < n-1, lower f i ≤ n*a := by
  intro i hi
  exact Nat.mul_le_mul (by omega) (hf (i+1) (by omega))

end Radix

end Newton

end ThreeBody.Space

module

public import ThreeBody.SpaceNewtonRibbonCode

/-! # Unsigned digits and exact coefficient sums. -/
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

/-- The i-th digit in radix 2^p. -/
def digit (p w i : ℕ) := w / (2^p)^i % 2^p

def encode (p n : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range n, (2^p)^i * f i

lemma digit_zero (p w : ℕ) : digit p w 0 = w % 2^p := by simp [digit]

lemma digit_succ (p w i : ℕ) : digit p w (i+1) = digit p (w / 2^p) i := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']

lemma digit_lt (p w i : ℕ) : digit p w i < 2^p := Nat.mod_lt _ (by positivity)

lemma digit_and (p w a i : ℕ) :
    digit p (w &&& a) i = (digit p w i &&& digit p a i) := by
  have hd : (w &&& a) / (2^p)^i = (w / (2^p)^i &&& a / (2^p)^i) := by
    rw [← pow_mul,←Nat.shiftRight_eq_div_pow,←Nat.shiftRight_eq_div_pow,
      ←Nat.shiftRight_eq_div_pow]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,Nat.testBit_shiftRight]
  rw [digit,hd,Nat.and_mod_two_pow,digit,digit]

lemma encode_succ (p n : ℕ) (f : ℕ → ℕ) :
    encode p (n+1) f = f 0 + 2^p * encode p n (fun i => f (i+1)) := by
  simp only [encode,sum_range_succ',pow_zero,one_mul,pow_succ',mul_assoc,mul_sum]
  rw [add_comm]

lemma encode_lt (hf : ∀ i < n, f i < 2^p) : encode p n f < (2^p)^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode, sum_range_succ,pow_succ]
    have a := ih (fun i hi => hf i (by omega))
    have b := Nat.mul_le_mul_left ((2^p)^n) (show f n + 1 ≤ 2^p from hf n (by omega))
    rw [mul_add,mul_one] at b
    unfold encode at a
    omega

lemma encode_digit (hw : w < (2^p)^n) : encode p n (digit p w) = w := by
  induction n generalizing w with
  | zero => simp [encode]; symm; simpa using hw
  | succ n ih =>
    rw [encode_succ,digit_zero]
    simp only [digit_succ]
    rw [ih ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [←pow_succ])),
      Nat.mod_add_div]

lemma digit_encode (hf : ∀ j < n, f j < 2^p) (hi : i < n) :
    digit p (encode p n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [encode_succ]
    cases i with
    | zero => rw [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      rw [digit_succ,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
      exact ih (f := fun j => f (j+1)) (fun j hj => hf _ (by omega)) (by omega)

lemma encode_add (p n : ℕ) (f g : ℕ → ℕ) :
    encode p n (fun i => f i + g i) = encode p n f + encode p n g := by
  simp only [encode,mul_add,sum_add_distrib]

lemma encode_scale (p n k : ℕ) (f : ℕ → ℕ) :
    encode p n (fun i => k * f i) = k * encode p n f := by
  simp only [encode,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma encode_mod (hp : 0 < p) (hs : ∑ i ∈ range n, f i < 2^p-1) :
    encode p n f % (2^p - 1) = ∑ i ∈ range n, f i := by
  have hb : (2:ℕ)^p ≡ 1 [MOD 2^p-1] := by
    have he : 2^p = 2^p - 1 + (1:ℕ) := by have := Nat.one_lt_two_pow hp.ne'; omega
    show 2^p % (2^p-1) = 1 % (2^p-1)
    exact (congrArg (fun z => z % (2^p-1)) he).trans (Nat.add_mod_left _ _)
  have h : encode p n f ≡ ∑ i ∈ range n, f i [MOD 2^p-1] := by
    induction n with
    | zero => simp [encode,Nat.ModEq]
    | succ n ih =>
      have ha : ∑ i ∈ range n, f i < 2^p-1 := by rw [sum_range_succ] at hs; omega
      simp only [encode,sum_range_succ]
      have he := (hb.pow n).mul_left (f n)
      rw [one_pow,mul_one,mul_comm] at he
      exact (ih ha).add he
  unfold Nat.ModEq at h
  exact h.trans (Nat.mod_eq_of_lt hs)

end Radix

end Newton

end ThreeBody.Space

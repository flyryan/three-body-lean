module

public import EqualStep.Arith

@[expose] public section
noncomputable section
namespace LineSign
open EqualStep.Pack Finset

/-- Mark the top bit in each of the first 2^h slots of d+1 bits. -/
def mask (d : ℕ) : ℕ → ℕ
  | 0 => 2^d
  | h+1 =>
    let m:=mask d h
    m ||| (m <<< ((d+1)*2^h))

def clear (d h n : ℕ) : Bool :=
  (n >>> ((d+1)*2^h) == 0) && (n &&& mask d h == 0)

variable {d h i n : ℕ}

lemma marked (d : ℕ) (a : i<2^h) :
    (mask d h).testBit (d+(d+1)*i)=true := by
  induction h generalizing i with
  | zero =>
    rw [show i=0 by simpa using a]
    simp [mask]
  | succ h ih =>
    simp only [mask,Nat.testBit_or]
    by_cases f : i<2^h
    · simp [ih f]
    have e : (d+1)*2^h ≤ (d+1)*i := Nat.mul_le_mul_left _ (le_of_not_gt f)
    have r : i-2^h<2^h := by rw [pow_succ] at a;omega
    have k : d+(d+1)*i ≥ (d+1)*2^h:=by omega
    have z : d+(d+1)*i-(d+1)*2^h=d+(d+1)*(i-2^h) := by
      rw [Nat.mul_sub];omega
    rw [Nat.testBit_shiftLeft,z]
    simp [ih r,k]

lemma bit (a : clear d h n=true) (i : ℕ) :
    (n/(2^(d+1))^i).testBit d=false := by
  rw [←pow_mul,←Nat.testBit_add]
  simp only [clear,Bool.and_eq_true,beq_iff_eq] at a
  by_cases k : i<2^h
  · have r:=congrArg (fun x=>Nat.testBit x (d+(d+1)*i)) a.2
    simpa [marked d k] using r
  have b:=(Nat.mul_le_mul_left (d+1) (le_of_not_gt k))
  let j:=d+(d+1)*i-(d+1)*2^h
  have t : (d+1)*2^h+j=d+(d+1)*i:=by unfold j;omega
  have r:=congrArg (fun x=>Nat.testBit x j) a.1
  simpa [t] using r

lemma digit_bound (a : clear d h n=true) (i : ℕ) : n/(2^(d+1))^i % 2^(d+1) < 2^d := by
  by_contra! b
  have v := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt b
    (Nat.mod_lt _ (by positivity))
  simp [bit a i] at v

end LineSign

module

public import EqualStep.Series
public import Mathlib.Data.Nat.Factorization.Defs

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

/-! A variable has a prime number as its identifier. A product of variables
has the product of their identifiers. This supports sparse polynomial
identities without an a priori box of exponents. -/

abbrev Env := ℕ → ℝ

def read (E : Env) (k : ℕ) : ℝ :=
  if k=0 then 0 else k.factorization.prod fun p n => E p ^ n

variable (E : Env) {a b : ℕ}

lemma read_one : read E 1=1 := by simp [read]

lemma read_prime (h : Nat.Prime a) : read E a=E a := by
  unfold read
  rw [ite_eq_right h.ne_zero,h.factorization,Finsupp.prod_single_index (by simp),pow_one]

lemma read_mul (u v : ℕ) : read E (u*v)=read E u*read E v := by
  by_cases x : u=0
  · simp [read,x]
  by_cases y : v=0
  · simp [read,y]
  unfold read
  rw [ite_eq_right (mul_ne_zero x y),ite_eq_right x,ite_eq_right y,Nat.factorization_mul x y]
  exact Finsupp.prod_add_index' (fun _=>pow_zero _) (fun _ _ _=>pow_add _ _ _)

lemma read_pow (k n : ℕ) : read E (k^n)=read E k^n := by
  induction n with
  | zero => simp [read_one]
  | succ n ih => rw [pow_succ,read_mul,ih,pow_succ]

def edge (E : Env) (u v : ℝ) (k : ℕ) : ℝ :=
  if k=2 then u else if k=3 then v else E k

lemma read_edge (k : ℕ) (i : ¬ 2∣k) (j : ¬ 3∣k) (u v : ℝ) :
    read (edge E u v) k=read E k := by
  have h : k≠0:=by intro a;apply i;rw [a];simp
  unfold read
  rw [ite_eq_right h,ite_eq_right h]
  apply Finsupp.prod_congr
  intro p hp
  have m:=Finsupp.mem_support_iff.mp hp
  have h₂ : p≠2:=by rintro rfl;exact m (Nat.factorization_eq_zero_of_not_dvd i)
  have h₃ : p≠3:=by rintro rfl;exact m (Nat.factorization_eq_zero_of_not_dvd j)
  simp only [edge,ite_eq_right h₂,ite_eq_right h₃]

lemma edge_key (n j k : ℕ) (u v : ℝ) (i : ¬ 2∣k) (l : ¬ 3∣k) :
    read (edge E u v) (2^n*3^j*k)=u^n*v^j*read E k := by
  rw [read_mul,read_mul,read_pow,read_pow,read_prime _ Nat.prime_two,
    read_prime _ Nat.prime_three,read_edge E k i l]
  simp [edge]

end LineJet

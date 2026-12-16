module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # A single bit test for a list of small coefficients -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Pack
open Polynomial
variable {a b c h k n m p j : ℕ}

/-- Nonnegative coefficients are stored in 48-bit slots, with unused bits
for coefficient growth during addition and convolution. -/
def base : ℕ := 2^48
def stripes (n : ℕ) : ℕ := (base^n-1)/(base-1)
def passes (k n a : ℕ) : Bool := a &&& (k * stripes n) == a

lemma base_pos : 0<base := by decide

lemma stripes_step (n : ℕ) : stripes (n+1)=1+base*stripes n := by
  have hp : 1<base := by decide
  have hl (m : ℕ) : stripes m * (base-1) = base^m-1 := by
    apply Nat.div_mul_cancel
    induction m with
    | zero => simp
    | succ m ih =>
      have ht : base^(m+1)-1=(base-1)+base*(base^m-1) := by
        rw [pow_succ,Nat.mul_sub_left_distrib,mul_one,mul_comm base (base^m)]
        have hh := Nat.le_mul_of_pos_left base (pow_pos base_pos m)
        omega
      rw [ht]
      exact dvd_add dvd_rfl (dvd_mul_of_dvd_right ih _)
  apply mul_right_cancel₀ (show base-1≠0 by omega)
  rw [hl,add_mul,one_mul,mul_assoc,hl,pow_succ]
  have hk : 0<base^n := pow_pos base_pos _
  rw [Nat.mul_sub_left_distrib,mul_one,mul_comm base (base^n)]
  have hh : base≤base^n*base := Nat.le_mul_of_pos_left _ hk
  omega

lemma shift_and (i j : ℕ) : (i &&& j)/base=i/base &&& (j/base) := by
  simp only [base,←Nat.shiftRight_eq_div_pow]
  exact Nat.eq_of_testBit_eq fun n => by simp [Nat.testBit_shiftRight]

lemma passes_nil (ha : passes k 0 a=true) : a=0 := by
  exact Eq.symm (by simpa [passes,stripes] using ha)

lemma mask_step (k n : ℕ) : k*stripes (n+1)=k+base*(k*stripes n) := by
  rw [stripes_step];ring

lemma front (hk : k<base) (ha : passes k (n+1) a=true) : a%base≤k := by
  have he := congrArg (fun i => i%base) (eq_of_beq ha)
  rw [mask_step] at he
  have hb (x y : ℕ) : (x &&& y)%base = x%base &&& (y%base) := Nat.and_mod_two_pow
  simp only [hb,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk] at he
  exact he ▸ Nat.and_le_right

lemma rest (hk : k<base) (ha : passes k (n+1) a=true) : passes k n (a/base)=true := by
  have he := congrArg (fun i => i/base) (eq_of_beq ha)
  rw [mask_step,shift_and,Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt hk,
    zero_add] at he
  exact beq_iff_eq.mpr he

end Pack

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution

module

public import ThreeBody.SpaceNewtonTightPhysical

/-! # Parallel small-digit tests for signed polynomial coefficients -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}

/-- `N` digits equal to 1 in radix `2^p`. Computed by one division. -/
def ones (p N : ℕ) : ℕ := ((1 <<< (p*N) : ℕ) - 1) / ((1 <<< p : ℕ) - 1)

lemma ones_mul (hp : 0 < p) (N : ℕ) :
    (2^p - 1) * ones p N + 1 = (2:ℕ)^(p*N) := by
  have hb : 1 < (2:ℕ)^p := one_lt_pow₀ (by decide) hp.ne'
  have he : ∃ m : ℕ, (2^p - 1) * m + 1 = (2:ℕ)^(p*N) := by
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨m,hm⟩ := ih
      refine ⟨1 + 2^p * m, ?_⟩
      rw [Nat.mul_succ, pow_add, ← hm, Nat.mul_add, mul_one,
        ← mul_assoc, mul_comm (2^p-1), mul_assoc, add_mul, one_mul, mul_comm _ (2^p)]
      omega
  obtain ⟨k,hk⟩ := he
  unfold ones
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [← hk, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

lemma ones_succ (hp : 0 < p) (N : ℕ) :
    ones p (N+1) = 1 + 2^p * ones p N := by
  have hb : 1 < (2:ℕ)^p := one_lt_pow₀ (by decide) hp.ne'
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^p-1 by omega)
  have hh := ones_mul hp (N+1)
  rw [Nat.mul_succ, pow_add, ← ones_mul hp N, add_mul, one_mul, mul_comm _ (2^p)] at hh
  rw [Nat.mul_add, mul_one, mul_left_comm (2^p-1) (2^p)]
  omega

lemma mask_div (mz : (q &&& r) = q) (p : ℕ) :
    ((q / 2^p) &&& (r / 2^p)) = q / 2^p := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    ← Nat.testBit_and, mz]

lemma mask_peel (hp : 0 < p) (hr : r < 2^p)
    (mz : (q &&& (r * ones p (N+1))) = q) :
    q % 2^p ≤ r ∧ ((q / 2^p) &&& (r * ones p N)) = q / 2^p := by
  rw [ones_succ hp, mul_add, mul_one, mul_left_comm r] at mz
  constructor
  · have mm := congrArg (· % (2:ℕ)^p) mz
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr] at mm
    exact mm ▸ Nat.and_le_right
  · have mm := mask_div mz p
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add] at mm
    exact mm

/-- Signed base-2^p digits after adding a fixed bias fit the indicated submask. -/
def Fits (p a N : ℕ) (Z : ℤ) : Prop :=
  let z := Z + ((a * ones p N : ℕ) : ℤ)
  0 ≤ z ∧ (z.toNat &&& ((2*a-1) * ones p N)) = z.toNat

instance fitsDec (p a N : ℕ) (Z : ℤ) : Decidable (Fits p a N Z) := by
  unfold Fits
  infer_instance

lemma small_digit (hp : 0 < p) (hb : W + 2*a < 2^p) (hu : U.natAbs ≤ W)
    (mz : Fits p a (N+1) (U + ((2^p : ℕ) : ℤ) * V)) :
    U.natAbs ≤ a ∧ Fits p a N V := by
  let z := U + ((2^p : ℕ) : ℤ) * V + ((a * ones p (N+1) : ℕ) : ℤ)
  have hz : 0 ≤ z := mz.1
  obtain ⟨hm,hn⟩ := mask_peel hp (show 2*a-1 < 2^p by omega)
    (show (z.toNat &&& ((2*a-1) * ones p (N+1))) = z.toNat from mz.2)
  let w := V + ((a * ones p N : ℕ) : ℤ)
  have eq : z = U + (a:ℤ) + ((2^p : ℕ) : ℤ) * w := by
    dsimp [z,w]
    rw [ones_succ hp]
    push_cast
    ring
  have hh : z = ((z.toNat % 2^p : ℕ) : ℤ) +
      ((2^p : ℕ) : ℤ) * ((z.toNat / 2^p : ℕ) : ℤ) := by
    exact (Int.toNat_of_nonneg hz).symm.trans (by exact_mod_cast (Nat.mod_add_div z.toNat (2^p)).symm)
  have hw : ((z.toNat / 2^p : ℕ) : ℤ) = w := by
    have hb' : 0 < ((2^p : ℕ) : ℤ) := by positivity
    rcases lt_trichotomy ((z.toNat / 2^p : ℕ) : ℤ) w with hl|hl|hl
    · have h1 := mul_le_mul_of_nonneg_left (show ((z.toNat / 2^p : ℕ) : ℤ)+1 ≤ w by omega) hb'.le
      rw [mul_add, mul_one] at h1
      omega
    · exact hl
    · have h1 := mul_le_mul_of_nonneg_left (show w+1 ≤ ((z.toNat / 2^p : ℕ) : ℤ) by omega) hb'.le
      rw [mul_add, mul_one] at h1
      omega
  rw [hw] at hh
  refine ⟨by omega, ?_⟩
  change 0 ≤ w ∧ (w.toNat &&& ((2*a-1) * ones p N)) = w.toNat
  rw [← hw, Int.toNat_natCast]
  exact ⟨by omega, hn⟩

end Ribbon

end Newton

end ThreeBody.Space

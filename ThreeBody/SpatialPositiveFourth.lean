module

public import ThreeBody.SpatialRadialVerdict
public import ThreeBody.MassMargin

/-! # Exact rational upper rounding of the fourth root -/
@[expose] public section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Release

variable {p : Parameters} {Q V : Triple 3} {a b r T : ℚ} {n : ℕ}

def fourthDigit (v : ℚ) := Nat.sqrt (Nat.sqrt ⌊v⌋₊)

def fourthAbove (v : ℚ) (bits : ℕ) : ℚ :=
  ((fourthDigit (v*(2^bits)^4) : ℚ)+1)/2^bits

lemma digit_bounds (m : ℕ) :
    m.sqrt.sqrt ^ 4 ≤ m ∧ m < (m.sqrt.sqrt+1)^4 := by
  have h₀ : m.sqrt ^ 2 ≤ m := by simpa only [sq] using Nat.sqrt_le m
  have h₁ : m.sqrt.sqrt ^ 2 ≤ m.sqrt := by simpa only [sq] using Nat.sqrt_le m.sqrt
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,pow_mul (m.sqrt.sqrt+1)]
  exact ⟨(Nat.pow_le_pow_left h₁ 2).trans h₀,
    (Nat.lt_succ_sqrt' m).trans_le (Nat.pow_le_pow_left (Nat.lt_succ_sqrt' m.sqrt) 2)⟩

theorem fourth_bounds (ha : 0 ≤ a) (n : ℕ) :
    (fourthAbove a n - 1/2^n)^4 ≤ a ∧ a < fourthAbove a n ^ 4 := by
  let c : ℚ := 2^n
  have hc : 0 < c := by unfold c; positivity
  have hm : 0 ≤ a*c^4 := by positivity
  obtain ⟨hl,hu⟩ := digit_bounds ⌊a*c^4⌋₊
  have h₀ : (fourthDigit (a*c^4) : ℚ)^4 ≤ a*c^4 := by
    exact le_trans (by unfold fourthDigit; exact_mod_cast hl) (Nat.floor_le hm)
  have h₁ : a*c^4 < ((fourthDigit (a*c^4) : ℚ)+1)^4 := by
    rw [←Nat.cast_one (R := ℚ),←Nat.cast_add,←Nat.cast_pow]
    exact (Nat.floor_lt hm).mp hu
  change (((fourthDigit (a*c^4) : ℚ)+1)/c - 1/c)^4 ≤ a ∧
    a < (((fourthDigit (a*c^4) : ℚ)+1)/c)^4
  rw [←sub_div,add_sub_cancel_right,div_pow,div_pow,div_le_iff₀ (by positivity),
    lt_div_iff₀ (by positivity)]
  exact ⟨h₀,h₁⟩

lemma fourthAbove_pos (a : ℚ) (n : ℕ) : 0 < fourthAbove a n := by
  unfold fourthAbove
  positivity

end ThreeBody.Exact.Parameters

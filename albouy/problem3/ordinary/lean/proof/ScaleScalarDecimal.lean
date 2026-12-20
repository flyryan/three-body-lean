import ScaleScalarAlgebraic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Localization.Integral

/-! A named multiplier and arbitrarily small algebraic multiples around an algebraic center. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled ScaleRay ScaleField ImpulseBridge
variable {K : Subfield ℝ} {m : Data} {n : ℕ} {c : Fin n → ℝ}
  {q v : Point} {x : ℝ}

open LiouvilleNumber

/-- Starts at n = 0, so the first tenth occurs twice. -/
def factor := liouvilleNumber 10

theorem decimal : 1/5 < factor ∧ factor < 11/50 := by
  have h : (1:ℝ)<10 := by norm_num
  have a := partialSum_add_remainder h 1
  have b := remainder_pos h 1
  have g := remainder_lt' 1 h
  norm_num [partialSum,Finset.sum_range_succ,Nat.factorial] at a g
  unfold factor
  constructor <;> linarith

theorem transcends : Transcendental ℚ factor := by
  have j : Transcendental ℤ factor := by
    simpa only [factor,Nat.cast_ofNat] using transcendental_liouvilleNumber
      (show 2 ≤ (10:ℕ) by decide)
  exact fun H => j ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr H)

/-- Moving by any nonzero algebraic multiple of the constant avoids the
algebraic numbers, even around a nonzero algebraic center. -/
theorem affine {u w : ℝ} (a : u ∈ A) (b : w ∈ A) (d : w ≠ 0) :
    Transcendental ℚ (u+w*factor) := by
  intro h
  have j := div_mem (sub_mem (in_A.mpr h) a) b
  apply transcends
  apply in_A.mp
  rwa [add_sub_cancel_left,mul_div_cancel_left₀ _ d] at j

theorem near_one {w : ℝ} (a : w ∈ A) (b : 0 < w) :
    1 < 1+w*factor ∧ 1+w*factor < 1+w ∧ Transcendental ℚ (1+w*factor) := by
  have lo : 0 < factor := lt_trans (by norm_num) decimal.1
  have hi : factor < 1 := lt_trans decimal.2 (by norm_num)
  exact ⟨lt_add_of_pos_right _ (mul_pos b lo),
    add_lt_add_right (mul_lt_of_lt_one_right b hi) _,affine (one_mem _) a b.ne'⟩

end
end Three.ScaleScalar

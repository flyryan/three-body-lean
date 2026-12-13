module

public import ThreeBody.RadialSeriesDates

/-! # Larger radial coefficients give strictly shorter times -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

lemma partial_grows (hx : 0 ≤ x) (h : x ≤ z) (hy : 0 ≤ y) (l : y ≤ v) (n : ℕ) :
    partialTime (n+1) x y + 2*(z-x)/3 ≤ partialTime (n+1) z v := by
  induction n with
  | zero =>
    rw [base,base]
    exact le_of_eq (by ring)
  | succ n ih =>
    rw [partial_add,partial_add,add_right_comm]
    exact add_le_add ih (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul h (pow_le_pow_left₀ hy l _) (by positivity) (hx.trans h))
        (by norm_num)) (by positivity))

theorem value_grows (hx : 0 ≤ x) (h : x < z) (hy : y ∈ Ico (0:ℝ) 1)
    (hv : v ∈ Ico (0:ℝ) 1) (l : y ≤ v) :
    value x y < value z v := by
  have h₁ := (lower_limit hx hy).comp (tendsto_add_atTop_nat 1)
  have h₂ := (lower_limit (hx.trans h.le) hv).comp (tendsto_add_atTop_nat 1)
  have ht : value x y + 2*(z-x)/3 ≤ value z v :=
    le_of_tendsto_of_tendsto' (h₁.add_const _) h₂ (partial_grows hx h.le hy.1 l)
  linarith only [ht,h]

theorem time_strict (he : 0 ≤ e) (hk : 0 < k) (ha : k < a) (hi : 0 < x) :
    radialTime e a x < radialTime e k x := by
  have hx := sqrt_pos.mpr hi
  have hp := hk.trans ha
  apply value_grows (scale_pos he hp hx).le _
    (fraction_range he hp hx.le) (fraction_range he hk hx.le)
  · exact div_le_div_of_nonneg_left (by positivity) (sum_pos he hk hx.le)
      (add_le_add_right ha.le _)
  · simp only [scale]
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (Real.sqrt_lt_sqrt (by positivity) (by linarith only [ha]))

end ThreeBody.Sundman.RadialSeries

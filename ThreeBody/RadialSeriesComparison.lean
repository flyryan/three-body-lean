module

public import ThreeBody.RadialSeriesTime

/-! # Time estimates in any nondecreasing clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

lemma lower_factor (hy : y ∈ Ico (0:ℝ) 1) (n : ℕ) :
    1 - y^n/(2*(n:ℝ)+1) ∈ Icc (0:ℝ) 1 := by
  have h := hy.1
  have hp := pow_le_one₀ h hy.2.le (n := n)
  exact ⟨sub_nonneg.mpr ((div_le_self (pow_nonneg h _) (by simp)).trans hp),
    sub_le_self _ (by positivity)⟩

lemma upper_factor (hy : y ∈ Ico (0:ℝ) 1) (n : ℕ) :
    1 ≤ 1 + y^n*(1-y)/2 :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg (pow_nonneg hy.1 _)
    (sub_nonneg.mpr hy.2.le)) (by norm_num))

/-- This formulation allows any nondecreasing time parametrization. -/
theorem lower_rate (he : 0 ≤ e) (hk : 0 < k) (hi : 0 < I t)
    (hd : HasDerivAt I (2*(r*d)) t) (ht : HasDerivAt U d t) (hd₀ : 0 ≤ d)
    (hr : -weight e k √(I t) ≤ r) (n : ℕ) :
    ∃ u ≥ 0, HasDerivAt (fun s => U s + lower n e k (I s)) u t := by
  have h := rates he hk hi hd
  refine ⟨_,?_,ht.add (partial_rate h n)⟩
  have hw := weight_pos he hk (sqrt_pos.mpr hi)
  have hv : -d ≤ r*d/weight e k √(I t) := by
    rw [le_div_iff₀ hw]
    linarith only [mul_le_mul_of_nonneg_right hr hd₀]
  have hb := lower_factor (fraction_range he hk (sqrt_nonneg (I t))) n
  linarith only [mul_le_mul_of_nonneg_right hv hb.1,
    mul_le_mul_of_nonneg_left hb.2 hd₀]

theorem upper_rate (he : 0 ≤ e) (hk : 0 < k) (hi : 0 < I t)
    (hd : HasDerivAt I (2*(r*d)) t) (ht : HasDerivAt U d t) (hd₀ : 0 ≤ d)
    (hr : r ≤ -weight e k √(I t)) (n : ℕ) :
    ∃ u ≥ 0, HasDerivAt (fun s => -(U s + upper n e k (I s))) u t := by
  have h := rates he hk hi hd
  refine ⟨_,?_,(ht.add (cap_rate h n)).neg⟩
  have hw := weight_pos he hk (sqrt_pos.mpr hi)
  have hv : r*d/weight e k √(I t) ≤ -d := by
    rw [div_le_iff₀ hw]
    linarith only [mul_le_mul_of_nonneg_right hr hd₀]
  have hb := upper_factor (fraction_range he hk (sqrt_nonneg (I t))) n
  linarith only [mul_le_mul_of_nonneg_right hv (zero_le_one.trans hb),
    mul_le_mul_of_nonneg_left hb hd₀]

end ThreeBody.Sundman.RadialSeries

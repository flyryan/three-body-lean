module

public import ThreeBody.RadialSeriesIntegral

/-! # Identifying the time series with a definite integral -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

lemma radial_rates (he : 0 ≤ e) (hk : 0 < k) (ht : 0 < t) :
    Rates (fun s => scale e k √(s^2)) (fun s => fraction e k √(s^2))
      (element e k t) t := by
  have hd : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
    simpa using hasDerivAt_pow 2 t
  have hh : element e k t = t / weight e k √(t^2) := by
    rw [element_at ht.le,Real.sqrt_sq ht.le,weight]
    have hs := Real.sqrt_pos.mpr ht
    field_simp
    exact sq_sqrt ht.le
  rw [hh]
  exact rates (I := fun s => s^2) he hk (sq_pos_of_pos ht) hd

lemma lower_flight (he : 0 ≤ e) (hk : 0 < k) (hx : 0 ≤ x) (n : ℕ) :
    lower n e k (x^2) ≤ flightTime e k x := by
  apply compare_from_zero (U := fun t => lower n e k (t^2)) (B := flightTime e k)
    ((lower_cont he hk n).comp (continuous_id.pow 2)) (flight_cont he hk) (by simp) _ hx
  intro t ht
  refine ⟨_,?_,(flight_rate he hk t).sub (partial_rate (radial_rates he hk ht) n)⟩
  exact sub_nonneg.mpr (mul_le_of_le_one_right (element_pos he hk ht).le
    (lower_factor (fraction_range he hk (sqrt_nonneg (t^2))) n).2)

lemma flight_upper (he : 0 ≤ e) (hk : 0 < k) (hx : 0 ≤ x) (n : ℕ) :
    flightTime e k x ≤ upper n e k (x^2) := by
  apply compare_from_zero (U := flightTime e k) (B := fun t => upper n e k (t^2))
    (flight_cont he hk) ((upper_cont he hk n).comp (continuous_id.pow 2)) (by simp) _ hx
  intro t ht
  refine ⟨_,?_,(cap_rate (radial_rates he hk ht) n).sub (flight_rate he hk t)⟩
  exact sub_nonneg.mpr (le_mul_of_one_le_right (element_pos he hk ht).le
    (upper_factor (fraction_range he hk (sqrt_nonneg (t^2))) n))

/-- The monotone finite bounds really enclose the time-of-flight
integral, including the zero-energy case. -/
theorem flight_series (he : 0 ≤ e) (hk : 0 < k) (hx : 0 < x) :
    flightTime e k √x = radialTime e k x := by
  apply le_antisymm
  · apply ge_of_tendsto (upper_tendsto he hk hx)
    filter_upwards with n
    simpa only [sq_sqrt hx.le] using flight_upper he hk (sqrt_nonneg x) n
  apply le_of_tendsto (lower_tendsto he hk hx)
  filter_upwards with n
  simpa only [sq_sqrt hx.le] using lower_flight he hk (sqrt_nonneg x) n

end ThreeBody.Sundman.RadialSeries

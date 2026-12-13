module

public import ThreeBody.RadialSeriesMotion

/-! # Monotonicity of the constant matching the instantaneous radial data -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

/-- The Kepler constant matching the measured size, inward rate
and total energy at a single instant. -/
def effective (e I r : ℝ) := (r^2-2*e*I)/(2*√I)

theorem effective_le (hi : 0 < x) :
    effective e x r ≤ k ↔ r^2 ≤ 2*e*x+2*k*√x := by
  rw [effective,div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem le_effective (hi : 0 < x) :
    k ≤ effective e x r ↔ 2*e*x+2*k*√x ≤ r^2 := by
  rw [effective,le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem effective_rate (hi : 0 < I t)
    (hi' : HasDerivAt I (2*(R t*d)) t)
    (hr' : HasDerivAt R ((v/2+e)*d) t) :
    HasDerivAt (fun s => effective e (I s) (R s))
      (R t * (I t*v-(R t)^2) * d / (2*√(I t)^3)) t := by
  have hs := sqrt_pos.mpr hi
  convert! ((hr'.pow 2).sub (hi'.const_mul (2*e))).div
    ((hi'.sqrt hi.ne').const_mul 2) (by positivity) using 1
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.sub_apply,Pi.pow_apply]
  field_simp
  simp only [sq_sqrt hi.le]
  ring

lemma weight_effective (he : 0 ≤ e) (hk : 0 < k) (hi : 0 < x)
    (hr : r ≤ 0) (h : effective e x r = k) : weight e k √x = -r := by
  have hs := weight_pos he hk (sqrt_pos.mpr hi)
  rw [← sq_eq_sq₀ hs.le (neg_nonneg.mpr hr),weight_sq he hk (sqrt_nonneg x),
    sq_sqrt hi.le,neg_sq]
  exact le_antisymm ((le_effective hi).mp h.ge) ((effective_le hi).mp h.le)

theorem lower_test (he : 0 ≤ e) (hk : 0 < k) (hi : 0 < x)
    (h : effective e x r ≤ k) : -weight e k √x ≤ r := by
  have hs := weight_pos he hk (sqrt_pos.mpr hi)
  apply neg_le.mp
  apply (neg_le_abs r).trans
  rw [←sq_le_sq₀ (abs_nonneg _) hs.le,sq_abs,weight_sq he hk (sqrt_nonneg x),sq_sqrt hi.le]
  exact (effective_le hi).mp h

theorem upper_test (he : 0 ≤ e) (hk : 0 < k) (hi : 0 < x)
    (hr : r ≤ 0) (h : k ≤ effective e x r) : r ≤ -weight e k √x := by
  rw [le_neg,←sq_le_sq₀ (weight_pos he hk (sqrt_pos.mpr hi)).le (neg_nonneg.mpr hr),
    weight_sq he hk (sqrt_nonneg x),sq_sqrt hi.le,neg_sq]
  exact (le_effective hi).mp h

end ThreeBody.Sundman.RadialSeries

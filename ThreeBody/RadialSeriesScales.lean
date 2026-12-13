module

public import ThreeBody.CollapseClock

/-! # The normalized variables for radial motion at nonnegative energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

/-- For x = √I the comparison motion has inward rate
√x √(2 (e x + k)). All formulas extend to x = 0. -/
def weight (e k x : ℝ) := √x * √(2*(e*x+k))

def scale (e k x : ℝ) := x * √x / √(2*(e*x+k))

def fraction (e k x : ℝ) := e*x/(e*x+k)

theorem sum_pos (he : 0 ≤ e) (hk : 0 < k) (hx : 0 ≤ x) : 0 < e*x+k :=
  add_pos_of_nonneg_of_pos (mul_nonneg he hx) hk

theorem weight_pos (he : 0 ≤ e) (hk : 0 < k) (hx : 0 < x) : 0 < weight e k x := by
  unfold weight
  positivity

theorem scale_pos (he : 0 ≤ e) (hk : 0 < k) (hx : 0 < x) : 0 < scale e k x := by
  unfold scale
  positivity

theorem fraction_range (he : 0 ≤ e) (hk : 0 < k) (hx : 0 ≤ x) :
    fraction e k x ∈ Ico (0:ℝ) 1 :=
  ⟨div_nonneg (mul_nonneg he hx) (sum_pos he hk hx).le,
    (div_lt_one (sum_pos he hk hx)).mpr (lt_add_of_pos_right _ hk)⟩

theorem weight_sq (he : 0 ≤ e) (hk : 0 < k) (hx : 0 ≤ x) :
    weight e k x ^ 2 = 2*e*x^2 + 2*k*x := by
  rw [weight,mul_pow,sq_sqrt hx,sq_sqrt (by positivity)]
  ring

theorem scale_eq (he : 0 ≤ e) (hk : 0 < k) (hx : 0 < x) :
    scale e k x = x^2 / weight e k x := by
  rw [scale,weight]
  have hs := Real.sqrt_pos.mpr hx
  have hd : 0 < √(2*(e*x+k)) := by positivity
  field_simp
  nlinarith [sq_sqrt hx.le]

theorem fraction_eq (he : 0 ≤ e) (hk : 0 < k) (hx : 0 < x) :
    fraction e k x = 2*e*x^2 / weight e k x ^ 2 := by
  have h := sum_pos he hk hx.le
  rw [fraction,weight_sq he hk hx.le,show 2*e*x^2+2*k*x = 2*x*(e*x+k) by ring]
  field_simp

end ThreeBody.Sundman.RadialSeries

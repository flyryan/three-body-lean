module

public import ThreeBody.RadialSeriesScales

/-! # Derivatives of the radial scale and energy fraction -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

/-- The normalized radial speed is r / weight. In the comparison
problem it is exactly −1. -/
def Rates (U B : ℝ → ℝ) (v t : ℝ) : Prop :=
  HasDerivAt U (v * ((3-B t)/2)) t ∧
  ∃ d, HasDerivAt B d t ∧ U t*d = v * B t*(1-B t)

lemma first_id (he : 0 ≤ e) (hk : 0 < k) (hx : 0 < x) (r : ℝ) :
    (((r/x * √x + x * (r/x/(2*√x))) * √(2*(e*x+k)) -
      x*√x * (2*(e*(r/x))/(2*√(2*(e*x+k))))) / (√(2*(e*x+k)))^2) =
      r / weight e k x * ((3-fraction e k x)/2) := by
  have hp := sum_pos he hk hx.le
  have hd : 0 < √(2*(e*x+k)) := by positivity
  have hs := sqrt_pos.mpr hx
  rw [weight,fraction]
  field_simp
  simp only [sq_sqrt hx.le]
  linear_combination r*x^2*e * sq_sqrt (by positivity : 0 ≤ 2*(x*e+k))

lemma second_id (he : 0 ≤ e) (hk : 0 < k) (hx : 0 < x) (r : ℝ) :
    scale e k x * ((e*(r/x)*(e*x+k) - e*x*(e*(r/x))) / (e*x+k)^2) =
      r / weight e k x * fraction e k x * (1-fraction e k x) := by
  have hp := sum_pos he hk hx.le
  have hd : 0 < √(2*(e*x+k)) := by positivity
  have hs := sqrt_pos.mpr hx
  rw [weight,fraction,scale]
  field_simp
  rw [sq_sqrt hx.le]

theorem scale_rate (he : 0 ≤ e) (hk : 0 < k) (hx : 0 < R t)
    (h : HasDerivAt R (r/R t) t) :
    Rates (fun u => scale e k (R u)) (fun u => fraction e k (R u))
      (r / weight e k (R t)) t := by
  have hh := (h.const_mul e).add_const k
  have hp := sum_pos he hk hx.le
  have hd := hh.const_mul 2
  constructor
  · rw [←first_id he hk hx]
    exact (h.mul (h.sqrt hx.ne')).div (hd.sqrt (by positivity)) (by positivity)
  exact ⟨_,(h.const_mul e).div hh hp.ne',second_id he hk hx r⟩

theorem rates (he : 0 ≤ e) (hk : 0 < k) (hi : 0 < I t)
    (h : HasDerivAt I (2*r) t) :
    Rates (fun u => scale e k √(I u)) (fun u => fraction e k √(I u))
      (r / weight e k √(I t)) t := by
  apply scale_rate (R := fun s => √(I s)) he hk (sqrt_pos.mpr hi)
  simpa only [mul_div_mul_left _ _ (show (2:ℝ) ≠ 0 from two_ne_zero)] using h.sqrt hi.ne'

end ThreeBody.Sundman.RadialSeries

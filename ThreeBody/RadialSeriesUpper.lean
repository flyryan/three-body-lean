module

public import ThreeBody.RadialSeriesInput

/-! # Strict improvement of the mass-only upper clock for positive energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

lemma positive_cap (he : 0 < e) (hk : 0 < k) (hx : 0 < x) :
    cap 1 (scale e k x) (fraction e k x) < 2*(x*√x)/(3*√(2*k)) := by
  rw [cap,base,tailSize,pow_one]
  norm_num
  have hg : 0 < e*x+k := by positivity
  have hw : 0 < √(2*(e*x+k)) := by positivity
  have hd : 0 < √(2*k) := by positivity
  have hsq : (2*k+3*(e*x))*√(2*k) < 2*(e*x+k)*√(2*(e*x+k)) := by
    rw [←sq_lt_sq₀ (by positivity) (by positivity),mul_pow,mul_pow (2*(e*x+k)),
      sq_sqrt (by positivity),sq_sqrt (by positivity)]
    have h₀ : 0 < 2*(e*x)^2*(3*k+4*(e*x)) := by positivity
    linarith only [h₀]
  rw [scale,fraction]
  field_simp
  rw [mul_comm e x,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) k] at hsq
  linarith only [hsq]

theorem shorter (he : 0 < e) (hk : 0 < k) (hi : 0 < x) :
    radialTime e k x < 2 * clock x / (3 * √(2*k)) :=
  (bracket he.le hk hi 1).2.trans_lt (positive_cap he hk (sqrt_pos.mpr hi))

theorem parabolic_upper (hk : 0 < k) (hi : 0 < x) :
    radialTime 0 k x = 2 * clock x / (3 * √(2*k)) := by
  unfold radialTime
  rw [show fraction 0 k √x = 0 by simp [fraction],value_zero
    (scale_pos le_rfl hk (sqrt_pos.mpr hi)).le]
  simp only [scale,clock,zero_mul,zero_add]
  ring

end ThreeBody.Sundman.RadialSeries

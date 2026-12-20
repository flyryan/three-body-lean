module

public import EqualStep.Clock

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

lemma origin (a : 0<ν) (e : Tendsto (fun t => q t-t*u-2*ν*u*Real.log t) atTop (𝓝 b)) :
    Tendsto (fun t => q (clock ν c t)-t*u) atTop (𝓝 (b+(ν+c)*u)) := by
  have d := ((clock_ratio (c:=c) a).log one_ne_zero).const_mul (2*ν*u)
  have j := (e.comp (clock_limit (c:=c) a)).add ((clock_log (c:=c) a).mul_const u)
  have y := j.add d
  simp only [Real.log_one,mul_zero,add_zero] at y
  refine y.congr' ?_
  filter_upwards [(clock_limit (c:=c) a).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℝ)] with t ht hp
  rw [Real.log_div ht.ne' hp.ne']
  dsimp [Function.comp]
  ring

lemma from_offset (f : Tendsto (fun t => q t-t*u) atTop (𝓝 b)) :
    Tendsto (fun t => q t/t) atTop (𝓝 u) := by
  have h := (f.div_atTop (tendsto_id : Tendsto (id : ℝ→ℝ) atTop atTop)).add_const u
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [id];field_simp;ring

lemma offset (a : 0<ν) (e : Tendsto (fun t => q t-t*u-2*ν*u*Real.log t) atTop (𝓝 b)) :
    Tendsto (fun t => rescale ν c q t-t*u) atTop (𝓝 (b+(2*ν+c)*u)) := by
  have f := origin (c:=c) a e
  have y := f.add ((from_offset (q:=fun t => q (clock ν c t)) f).const_mul ν)
  convert y using 1
  · funext t
    unfold rescale scale
    ring
  · congr 1;ring

/-- Physical velocity of the adjusted position in the new time variable. -/
def tangent (ν c : ℝ) (q v : ℝ → ℝ) (t : ℝ) :=
  -ν/t^2*q (clock ν c t)+v (clock ν c t)/scale ν t

lemma adjusted_pos (a : 0<ν) (e : 0<t)
    (d : HasDerivAt q (v (clock ν c t)) (clock ν c t)) :
    HasDerivAt (rescale ν c q) (tangent ν c q v t) t := by
  have l := d.comp t (clock_deriv a e)
  have v₀ := (scale_deriv (ν:=ν) e).fun_mul l
  convert v₀ using 1
  · rfl
  · have h := scale_pos a e
    simp only [tangent,Function.comp_apply]
    field_simp

lemma second_factor (e : 0<t) :
    HasDerivAt (fun x : ℝ => -ν/x^2) (2*ν/t^3) t := by
  convert (hasDerivAt_const t (-ν)).fun_div ((hasDerivAt_id' t).pow 2)
    (by simpa using pow_ne_zero 2 e.ne') using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
  field_simp;ring

lemma adjusted_vel (a : 0<ν) (e : 0<t)
    (d : HasDerivAt q (v (clock ν c t)) (clock ν c t))
    (w : HasDerivAt v (f (clock ν c t)) (clock ν c t)) :
    HasDerivAt (tangent ν c q v)
      ((2*ν*(rescale ν c q t/t) + (t/scale ν t)^2*f (clock ν c t))/scale ν t/t/t) t := by
  have h := scale_pos a e
  have d₀ := clock_deriv (c:=c) a e
  have d₁ := (second_factor (ν:=ν) e).fun_mul (d.comp t d₀)
  have d₂ := (w.comp t d₀).fun_div (scale_deriv e) h.ne'
  convert d₁.fun_add d₂ using 1
  · rfl
  · simp only [rescale,Function.comp_apply]
    field_simp;ring

end EqualStep

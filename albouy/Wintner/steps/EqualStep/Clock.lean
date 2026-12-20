module

public import EqualStep.Equation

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

/-- Kepler scaling for a central limiting formation, with radial force −2ν. -/
def scale (ν t : ℝ) := 1+ν/t
def clock (ν c t : ℝ) := t-2*ν*Real.log (t+ν)+ν/scale ν t+c
def rescale (ν c : ℝ) (q : ℝ → ℝ) (t : ℝ) := scale ν t * q (clock ν c t)

lemma scale_pos (a : 0<ν) (e : 0<t) : 0<scale ν t := by unfold scale;positivity

lemma scale_deriv (e : 0<t) :
    HasDerivAt (scale ν) (-ν/t^2) t := by
  have z := (hasDerivAt_const t ν).fun_div (hasDerivAt_id' t) e.ne'
  unfold scale
  simpa only [zero_mul,mul_one,zero_sub] using z.const_add 1

lemma scale_eq (e : 0<t) : scale ν t=(t+ν)/t := by unfold scale;field_simp

lemma clock_deriv (a : 0<ν) (e : 0<t) :
    HasDerivAt (clock ν c) (1/scale ν t^2) t := by
  have g := (((hasDerivAt_id' t).add_const ν).log (by dsimp;positivity)).const_mul (2*ν)
  have h := (hasDerivAt_const t ν).fun_div (scale_deriv e) (scale_pos a e).ne'
  convert (((hasDerivAt_id' t).fun_sub g).fun_add h).add_const c using 1
  · rfl
  rw [scale_eq e];field_simp;ring

lemma scale_limit : Tendsto (scale ν) atTop (𝓝 1) := by
  unfold scale
  simpa only [id_eq,add_zero] using ((tendsto_const_nhds (x:=ν)).div_atTop
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)).const_add 1

lemma scale_regular : Regular n (scale ν) := by
  exact (regular_const n 1).add ⟨_,((const ν n).shift).down (Nat.le_succ n)⟩

lemma clock_log (a : 0<ν) :
    Tendsto (fun t => clock ν c t-t+2*ν*Real.log t) atTop (𝓝 (ν+c)) := by
  have h := ((scale_limit (ν:=ν)).log one_ne_zero).const_mul (2*ν)
  have k := ((tendsto_const_nhds (x:=ν)).div (scale_limit (ν:=ν)) one_ne_zero).add_const c
  have u := k.sub h
  simp only [Real.log_one,mul_zero,sub_zero,div_one] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
  simp only [Pi.div_apply,clock]
  rw [scale_eq h,Real.log_div (by positivity) h.ne']
  ring

lemma clock_ratio (a : 0<ν) : Tendsto (fun t => clock ν c t/t) atTop (𝓝 1) := by
  have h := (clock_log (c:=c) a).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have u : Tendsto (fun t : ℝ => Real.log t/t) atTop (𝓝 0) := by
    simpa using beats X (r:=1) (by norm_num)
  have h' := (h.sub (u.const_mul (2*ν))).add_const 1
  simp only [mul_zero,sub_zero,zero_add] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [id_eq]
  field_simp;ring

lemma clock_limit (a : 0<ν) : Tendsto (clock ν c) atTop atTop := by
  have u := tendsto_id.atTop_mul_pos zero_lt_one (clock_ratio (c:=c) a)
  apply u.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [id,mul_div_cancel₀ _ ht.ne']

end EqualStep

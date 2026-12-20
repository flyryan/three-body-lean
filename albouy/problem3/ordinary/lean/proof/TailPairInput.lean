import TailFlightFinal
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Logarithmic coordinates based on physical elapsed time. -/
namespace Three.TailPair
noncomputable section
open RealPhase TailKernel TailChart TailFlight PathForce Filter Topology
variable {m : Data} {a b : Point} {k T s : ℝ} {H : Track}

abbrev XY := ℝ × ℝ
def input (s T : ℝ) : XY := (T⁻¹, T⁻¹*(Real.log T+s))
def denom (x : XY) := 1+4*x.1
def z (x : XY) := x.1 / denom x
def ell (x : XY) := (x.2 + x.1 * Real.log (denom x)) / denom x

def alter (m : Data) (k : ℝ) (a b : Point) (s : ℝ) := b - (k*s) • A m a

def param (m : Data) (k : ℝ) (a b : Point) (x : XY) : Params :=
  (k*z x, a, z x • b - (k*ell x) • A m a)

theorem denom_zero : denom 0=1 := by simp [denom]
theorem z_zero : z 0=0 := by simp [z]
theorem ell_zero : ell 0=0 := by simp [ell]

theorem param_zero (m : Data) (k : ℝ) (a b : Point) :
    param m k a b 0=(0,a,0) := by simp [param,z_zero,ell_zero]

theorem denom_an : AnalyticAt ℝ denom 0 := by
  have c : AnalyticAt ℝ (fun _ : XY => (1 : ℝ)) 0 := analyticAt_const
  have d : AnalyticAt ℝ (fun _ : XY => (4 : ℝ)) 0 := analyticAt_const
  exact c.add (d.mul analyticAt_fst)

theorem z_an : AnalyticAt ℝ z 0 := by
  have h : AnalyticAt ℝ (fun x : XY => x.1) 0 := analyticAt_fst
  have q : denom 0≠0 := by rw [denom_zero];norm_num
  exact h.div denom_an q

theorem ell_an : AnalyticAt ℝ ell 0 := by
  have h := (analyticAt_log (show 0 < denom 0 by rw [denom_zero];exact zero_lt_one)).comp_of_eq
    denom_an rfl
  exact (analyticAt_snd.add (analyticAt_fst.mul h)).div denom_an (by rw [denom_zero];norm_num)

theorem param_an (m : Data) (k : ℝ) (a b : Point) :
    AnalyticAt ℝ (param m k a b) 0 := by
  have c : AnalyticAt ℝ (fun _ : XY => k) 0 := analyticAt_const
  have g : AnalyticAt ℝ (fun _ : XY => b) 0 := analyticAt_const
  have h : AnalyticAt ℝ (fun _ : XY => A m a) 0 := analyticAt_const
  have w : AnalyticAt ℝ (fun _ : XY => a) 0 := analyticAt_const
  exact (c.mul z_an).prod (w.prod ((z_an.smul g).sub ((c.mul ell_an).smul h)))

theorem denom_input (s : ℝ) (h : 0 < T) : T*denom (input s T) = T+4 := by
  simp only [input, denom]
  field_simp

theorem z_input (s : ℝ) (h : 0 < T) : z (input s T) = clock T ^ 2 := by
  have e := denom_input s h
  have n : denom (input s T) ≠ 0 := right_ne_zero_of_mul (e.trans_ne (by linarith))
  apply mul_left_cancel₀ (show T+4 ≠ 0 by linarith)
  rw [clock_eq (by linarith), ←e, z, mul_assoc, mul_div_cancel₀ _ n]
  exact mul_inv_cancel₀ h.ne'

theorem log_input (s : ℝ) (h : 0 < T) :
    ell (input s T) = clock T ^ 2 * (Real.log (T+4)+s) := by
  have e := denom_input s h
  have n : denom (input s T) ≠ 0 := right_ne_zero_of_mul (e.trans_ne (by linarith))
  rw [←z_input s h, ←e,Real.log_mul h.ne' n,ell,z]
  change (T⁻¹*(Real.log T+s)+T⁻¹*Real.log (denom (input s T)))/denom (input s T) =
    T⁻¹/denom (input s T)*(Real.log T+Real.log (denom (input s T))+s)
  ring

theorem log_clock (h : 0 < T) : 2*Real.log (clock T) = -Real.log (T+4) := by
  rw [clock,Real.log_inv,Real.log_sqrt (by linarith : 0≤T+4)]
  ring

theorem match_input (m : Data) (k : ℝ) (a b : Point) (s : ℝ) (h : 0 < T) :
    param m k a b (input s T) = data m k a (alter m k a b s) (spot T) := by
  rw [param, z_input s h, log_input s h, data, translate, spot_value (by linarith : -3 < T)]
  congr 2
  funext i
  simp only [alter, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,smul_eq_mul]
  linear_combination -k * clock T^2 * A m a i * log_clock h

end
end Three.TailPair

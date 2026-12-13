module

public import ThreeBody.PairInverse

/-! # The singular powers of the size and time thresholds at a binary direction -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

variable [ProperSpace E] {A : Axes E}

open EndGap Hill Slice

lemma factor_square (ha : 0 ≤ a) : factor a ^ 2 = a ^ 3 := by
  rw [factor,mul_pow,sq_sqrt ha]
  ring

/-- At fixed energy −1 this is the seventh power of the largest span,
multiplied by the observed close fraction. -/
theorem cutoff_limit (A : Axes E) (M : Masses) :
    Tendsto (fun a => a * ((gauge A M (unitLine a))⁻¹) ^ 7) (𝓝[>] (0:ℝ))
      (𝓝 (coefficient M * EndGap.binding M ^ 7)) := by
  have h := (inverse_endpoint A M).product
  rw [div_one] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  simp only [Function.comp_apply,targeting_finish,clipped_eq ha,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,unitLine,mul_one]
  ring

theorem gauge_limit (A : Axes E) (M : Masses) :
    Tendsto (fun a => gauge A M (unitLine a) ^ 7 / a) (𝓝[>] (0:ℝ))
      (𝓝 ((coefficient M * EndGap.binding M ^ 7)⁻¹)) := by
  have hp := mul_pos (coefficient_pos M) (pow_pos (binding_pos M) 7)
  apply ((cutoff_limit A M).inv₀ hp.ne').congr
  intro a
  simp [inv_pow,mul_comm,div_eq_mul_inv]

lemma boundary_clock (A : Axes E) (M : Masses) (ha : a ∈ Ioo (0:ℝ) 1) :
    delay A M (unitLine a) = duration (targeting A M a) * factor (gauge A M (unitLine a)) := by
  have he := targeting_finish A M a
  rw [clipped_eq ha] at he
  rw [delay,elapsed_eq one_pos _ he]

lemma clock_identity (M : Masses) :
    (freeTime M * factor (EndGap.binding M)) ^ 14 *
      ((coefficient M * EndGap.binding M ^ 7)⁻¹) ^ 3 =
        freeTime M ^ 14 / coefficient M ^ 3 := by
  have hh := binding_pos M
  have he : factor (EndGap.binding M) ^ 14 = (EndGap.binding M ^ 3) ^ 7 :=
    (pow_mul (factor (EndGap.binding M)) 2 7).trans (congrArg (· ^ 7) (factor_square hh.le))
  rw [mul_pow,he]
  field_simp

/-- The time infimum for a unit-span photograph tends to zero with
exponent 3/14. All constants are functions of the masses and gravity. -/
theorem delay_limit (A : Axes E) (M : Masses) :
    Tendsto (fun a => delay A M (unitLine a) ^ 14 / a ^ 3) (𝓝[>] (0:ℝ))
      (𝓝 (freeTime M ^ 14 / coefficient M ^ 3)) := by
  have h := ((inverse_endpoint A M).duration.pow 14).mul ((gauge_limit A M).pow 3)
  rw [div_one,clock_identity] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  simp only [Function.comp_apply,boundary_clock A M ha,mul_pow,div_pow]
  have he : factor (gauge A M (unitLine a)) ^ 14 = (gauge A M (unitLine a) ^ 3) ^ 7 :=
    (pow_mul _ 2 7).trans (congrArg (· ^ 7) (factor_square (gauge_nonneg A M _)))
  rw [he]
  ring

end Edge

end ThreeBody.Release

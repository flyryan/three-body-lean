module

public import ThreeBody.PairThresholds

/-! # Exact exponents for the inverse scale and the first possible time -/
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

/-- A positive finite limit at one exponent, zero at all smaller exponents
and divergence at all larger ones. This concerns a limit at one endpoint. -/
structure Critical (f : ℝ → ℝ) (b c : ℝ) : Prop where
  positive : 0 < c
  exactRate : Tendsto (fun a => f a / a ^ b) (𝓝[>] (0:ℝ)) (𝓝 c)
  slower : ∀ d : ℝ, d < b → Tendsto (fun a => f a / a ^ d) (𝓝[>] (0:ℝ)) (𝓝 0)
  faster : ∀ d : ℝ, b < d → Tendsto (fun a => f a / a ^ d) (𝓝[>] (0:ℝ)) atTop

lemma power_zero (hd : 0 < d) :
    Tendsto (fun a : ℝ => a ^ d) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [Real.zero_rpow hd.ne'] using ht.rpow_const (Or.inr hd.le)
  filter_upwards [self_mem_nhdsWithin] with a ha using Real.rpow_pos_of_pos ha d

theorem critical_of_limit {f : ℝ → ℝ} (hc : 0 < c)
    (H : Tendsto (fun a => f a / a ^ b) (𝓝[>] (0:ℝ)) (𝓝 c)) : Critical f b c := by
  refine ⟨hc,H,?_,?_⟩
  · intro d hd
    have hh := H.mul (tendsto_nhdsWithin_iff.mp (power_zero (sub_pos.mpr hd))).1
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hp : 0 < a := ha
    rw [Real.rpow_sub hp]
    have := Real.rpow_pos_of_pos hp b
    field_simp
  intro d hd
  have hh := tendsto_inv_nhdsGT_zero.comp (power_zero (sub_pos.mpr hd))
  apply (H.pos_mul_atTop hc hh).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp : 0 < a := ha
  simp only [Function.comp_apply,Real.rpow_sub hp,inv_div]
  have := Real.rpow_pos_of_pos hp b
  field_simp

theorem inverse_size_exponent (A : Axes E) (M : Masses) :
    Critical (fun a => gauge A M (unitLine a)) (1/7)
      (((coefficient M * EndGap.binding M ^ 7)⁻¹) ^ (1/7 : ℝ)) := by
  apply critical_of_limit (Real.rpow_pos_of_pos
    (inv_pos.mpr (mul_pos (coefficient_pos M) (pow_pos (binding_pos M) 7))) _)
  apply ((gauge_limit A M).rpow_const (p := 1/7) (Or.inr (by norm_num))).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp : 0 < a := ha
  have hg := gauge_nonneg A M (unitLine a)
  rw [Real.div_rpow (pow_nonneg hg _) hp.le,one_div,← Nat.cast_ofNat (n := 7) (R := ℝ),
    Real.pow_rpow_inv_natCast hg (by decide)]

theorem waiting_exponent (A : Axes E) (M : Masses) :
    Critical (fun a => delay A M (unitLine a)) (3/14)
      ((freeTime M ^ 14 / coefficient M ^ 3) ^ (1/14 : ℝ)) := by
  apply critical_of_limit (Real.rpow_pos_of_pos
    (div_pos (pow_pos (freeTime_pos M) 14) (pow_pos (coefficient_pos M) 3)) _)
  apply ((delay_limit A M).rpow_const (p := 1/14) (Or.inr (by norm_num))).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  have hp := ha.1
  have ht := (delay_bounds A M (unitLine_mem ha)).1
  have he : (1/14:ℝ) = ((14:ℕ):ℝ)⁻¹ := by norm_num
  rw [Real.div_rpow (pow_nonneg ht _) (pow_nonneg hp.le _),he,
    Real.pow_rpow_inv_natCast ht (by decide),← Real.rpow_natCast_mul hp.le]
  norm_num [div_eq_mul_inv]

end Edge

end ThreeBody.Release

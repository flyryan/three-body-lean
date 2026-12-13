module

public import ThreeBody.ArrivalClock

/-! # A continuous lower limit for the time to a prescribed lineup -/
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

open Hill Slice

lemma factor_inv (a : ℝ) : factor a⁻¹ = (factor a)⁻¹ := by
  rw [factor,Real.sqrt_inv,factor,mul_inv]

lemma factor_mul (ha : 0 ≤ a) (b : ℝ) : factor (a*b) = factor a * factor b := by
  rw [factor,Real.sqrt_mul ha,factor,factor];ring

lemma energy_clock (A : Axes E) (M : Masses) (hh : 0 < h)
    (hs : h • s ∈ closure (possible E M 1)) :
    elapsed A M hh s = elapsed A M one_pos (h • s) / factor h := by
  simpa only [mul_one,inv_smul_smul₀ hh.ne'] using elapsed_scale A A M one_pos hh hs

/-- Infimum over durations of genuine first falls, always excluded. -/
def delay (A : Axes E) (M : Masses) (s : Triple) :=
  elapsed A M one_pos ((gauge A M s)⁻¹ • s) * factor (gauge A M s)

lemma last_record (A : Axes E) (M : Masses) (hs : s ∈ lineSet) :
    (gauge A M s)⁻¹ • s ∈ closure (possible E M 1) := by
  by_cases hp : Hill.positive s
  · exact ((gauge_defined A M hp hs.1).limit _ (gauge_defined A M hp hs.1).pos.le).mpr le_rfl
  rw [gauge_zero A M hp,inv_zero,zero_smul]
  exact subset_closure ⟨_,origin_hit A M one_pos⟩

theorem delay_clock (A : Axes E) (M : Masses) (hp : Hill.positive s) (hl : OnLine s) :
    delay A M s = elapsed A M (inv_pos.mpr (gauge_positive A M hp hl)) s := by
  have hs : s ∈ lineSet := ⟨hl,hp.1.le,hp.2.1.le,hp.2.2.le⟩
  rw [delay,energy_clock A M _ (last_record A M hs),factor_inv,div_inv_eq_mul]

lemma delay_zero (A : Axes E) (M : Masses) (hn : ¬ Hill.positive s) : delay A M s = 0 := by
  simp [delay,gauge_zero A M hn,factor]

lemma delay_positive (A : Axes E) (M : Masses) (hp : Hill.positive s) (hl : OnLine s) :
    0 < delay A M s := by
  have hs : s ∈ lineSet := ⟨hl,hp.1.le,hp.2.1.le,hp.2.2.le⟩
  exact mul_pos (elapsed_bounds A M one_pos (last_record A M hs)).1
    (factor_pos (gauge_positive A M hp hl))

lemma delay_bounds (A : Axes E) (M : Masses) (hs : s ∈ lineSet) :
    0 ≤ delay A M s ∧ delay A M s ≤ timeBound M 1 * factor (gauge A M s) := by
  have hf : 0 ≤ factor (gauge A M s) := mul_nonneg (gauge_nonneg A M s) (sqrt_nonneg _)
  obtain ⟨ht,hu⟩ := elapsed_bounds A M one_pos (last_record A M hs)
  exact ⟨mul_nonneg ht.le hf,mul_le_mul_of_nonneg_right hu hf⟩

theorem delay_cont (A : Axes E) (M : Masses) : ContinuousOn (delay A M) lineSet := by
  intro s hs
  have hg := gauge_cont A M s hs
  have hf := factor_cont.continuousAt.comp_continuousWithinAt hg
  by_cases hp : Hill.positive s
  · have hu := (hg.inv₀ (gauge_positive A M hp hs.1).ne').smul continuousWithinAt_id
    exact ((elapsed_cont A M one_pos _ (last_record A M hs)).comp (f := fun u => (gauge A M u)⁻¹ • u) hu
      (fun _ h => last_record A M h)).mul hf
  have hw := hf.tendsto.const_mul (timeBound M 1)
  rw [ContinuousWithinAt,delay_zero A M hp]
  simp only [Function.comp_apply,gauge_zero A M hp,factor,zero_mul,mul_zero] at hw
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
  · filter_upwards [self_mem_nhdsWithin] with s hs using (delay_bounds A M hs).1
  filter_upwards [self_mem_nhdsWithin] with s hs using (delay_bounds A M hs).2

theorem delay_scale (A : Axes E) (M : Masses) (hs : s ∈ lineSet) (hr : 0 ≤ r) :
    delay A M (r • s) = factor r * delay A M s := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,zero_smul,delay_zero A M (by simp [Hill.positive])]
    simp [factor]
  rw [delay,delay,gauge_scale A M hs hr,factor_mul hr,mul_inv,smul_smul,
    mul_right_comm,inv_mul_cancel₀ h.ne',one_mul]
  ring

end Edge

end ThreeBody.Release

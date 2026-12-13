module

public import ThreeBody.PairUniversal
public import ThreeBody.PairExponents

/-! # The first three nonzero terms of the spacing map and the first time correction -/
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

def imageFraction (A : Axes E) (M : Masses) (hh : 0 < h) (a : ℝ) :=
  fraction (finish (starting A M hh a))

def unitDuration (A : Axes E) (M : Masses) (hh : 0 < h) (a : ℝ) :=
  let x := starting A M hh a
  duration x / factor (source x).1

theorem normalized_sample (A : Axes E) (M : Masses) (hh : 0 < h) :
    ∃ D : ℝ → Sample M, Thin (𝓝[>] (0:ℝ)) D ∧
      ∀ a : ℝ, (D a).ε = clipped a ∧ (D a).ratio = imageFraction A M hh a ∧
        (D a).T = unitDuration A M hh a := by
  choose D hD using fun a => sample_of_record hh (starting A M hh a)
    (arc_result A M hh .two (odds a)).2.1 (starting_source A M hh a).1
  have hi (a) := (hD a).initial.trans (starting_source A M hh a).2
  exact ⟨D,(endpoint A M hh).small.congr (fun a => (hD a).initial.symm),
    fun a => ⟨hi a,(hD a).final,(hD a).time⟩⟩

/-- The Taylor-type statement is a limit of values. No derivative or
analyticity of the boundary map at the missing point is presupposed. -/
theorem ninth (A : Axes E) (M : Masses) (hh : 0 < h) :
    Tendsto (fun a => (imageFraction A M hh a - coefficient M * a^7 * (1 + 7/2*a)) / a^9)
      (𝓝[>] (0:ℝ)) (𝓝 (coefficient M * (133/16))) := by
  obtain ⟨D,H,hD⟩ := normalized_sample A M hh
  apply H.ratio_second.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  rw [(hD a).1,(hD a).2.1,clipped_eq ha]
  have := ha.1
  field_simp

theorem eighth (A : Axes E) (M : Masses) (hh : 0 < h) :
    Tendsto (fun a => (imageFraction A M hh a - coefficient M * a^7) / a^8)
      (𝓝[>] (0:ℝ)) (𝓝 (coefficient M * (7/2))) := by
  obtain ⟨D,H,hD⟩ := normalized_sample A M hh
  apply H.ratio_first.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  rw [(hD a).1,(hD a).2.1,clipped_eq ha]
  have := ha.1
  field_simp

theorem seventh (A : Axes E) (M : Masses) (hh : 0 < h) :
    Tendsto (fun a => imageFraction A M hh a / a^7) (𝓝[>] (0:ℝ)) (𝓝 (coefficient M)) := by
  obtain ⟨D,H,hD⟩ := normalized_sample A M hh
  apply H.seventh.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  rw [(hD a).1,(hD a).2.1,clipped_eq ha]

theorem time_shift (A : Axes E) (M : Masses) (hh : 0 < h) :
    Tendsto (fun a => (unitDuration A M hh a - freeTime M) / a^3) (𝓝[>] (0:ℝ))
      (𝓝 (responseTime M)) := by
  apply (endpoint A M hh).correction.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
  simp only [Function.comp_apply,(starting_source A M hh a).2,clipped_eq ha,unitDuration]

end Edge

end ThreeBody.Release

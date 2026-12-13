module

public import ThreeBody.TiltAll

/-! # The time change switches sign at the two critical inclinations -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

variable [CompleteSpace E] {Z : ι → Bodies E}

theorem angle_limit (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hc : Tendsto (fun i => cosine M (Z i)) L (𝓝 c)) :
    Tendsto (fun i => remaining M (Z i) / ratio M (Z i)^6) L (𝓝 (gapFactor M c)) ∧
    Tendsto (fun i => (scaledTime M (Z i) - freeFall M) / ratio M (Z i)^3) L
      (𝓝 (timeFactor M c)) := by
  obtain ⟨_,_,ht,hg,_⟩ := all_angles M hz he
  have h₁ : Continuous (gapFactor M) := by unfold gapFactor; fun_prop
  have h₂ : Continuous (timeFactor M) := by unfold timeFactor; fun_prop
  constructor
  · simpa only [Function.comp_apply,zero_add,sub_add_cancel] using
      hg.add (h₁.continuousAt.tendsto.comp hc)
  simpa only [Function.comp_apply,timeError,zero_add,sub_add_cancel] using
    ht.add (h₂.continuousAt.tendsto.comp hc)

theorem clock_sign (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hc : Tendsto (fun i => cosine M (Z i)) L (𝓝 c)) :
    (3*c^2 < 1 → ∀ᶠ i in L, scaledTime M (Z i) < freeFall M) ∧
    (1 < 3*c^2 → ∀ᶠ i in L, freeFall M < scaledTime M (Z i)) ∧
    (3*c^2 = 1 → Tendsto (fun i => (scaledTime M (Z i) - freeFall M) /
      ratio M (Z i)^3) L (𝓝 0)) := by
  have hh := (angle_limit M hz he hc).2
  have hd := distant_pos M
  have hs := strength_pos M
  have hp : 0 < 11 * π * distant M := by positivity
  have hw : 0 < 64 * strength M * √(2*strength M) := by positivity
  refine ⟨?_,?_,?_⟩
  · intro h
    have hf : timeFactor M c < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (sub_neg.mpr h)) hw
    filter_upwards [hh.eventually (gt_mem_nhds hf)] with i hi
    exact sub_neg.mp (lt_of_not_ge fun hn => (show (scaledTime M (Z i) - freeFall M) /
      ratio M (Z i)^3 < 0 from hi).not_ge
        (div_nonneg hn (pow_pos (ratio_pos M (hz i)) 3).le))
  · intro h
    have hf : 0 < timeFactor M c :=
      div_pos (mul_pos hp (sub_pos.mpr h)) hw
    filter_upwards [hh.eventually (lt_mem_nhds hf)] with i hi
    exact sub_pos.mp ((div_pos_iff_of_pos_right (pow_pos (ratio_pos M (hz i)) 3)).mp hi)
  intro h
  simpa only [timeFactor,h,sub_self,mul_zero,zero_div] using hh

end Far

end ThreeBody.Release
